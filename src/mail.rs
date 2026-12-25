use crate::config::{lang_en, save_state, tr, unix_now, Account, Config, FolderState, PersistedState};
use base64::Engine;
use imap::types::NameAttribute;
use imap::Session;
use native_tls::TlsConnector;
use serde::Serialize;
use std::collections::{HashMap, HashSet};
use std::io::{Read, Write};
use std::net::{TcpStream, ToSocketAddrs};
use std::path::PathBuf;
use std::sync::atomic::{AtomicIsize, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
use windows_sys::Win32::Foundation::HWND;
use windows_sys::Win32::UI::WindowsAndMessaging::PostMessageW;

pub const WM_APP_MAIL: u32 = 0x8001;
pub const WM_APP_STATUS: u32 = 0x8002;

const MAX_BATCH: usize = 20;
const SEEN_MAX_AGE: i64 = 7 * 86400;
const SEEN_MAX_COUNT: usize = 5000;

pub const STATUS_CONNECTING: u8 = 0;
pub const STATUS_OK: u8 = 1;
pub const STATUS_ERROR: u8 = 2;

#[derive(Clone, serde::Deserialize, Serialize, Debug)]
pub struct MailItem {
    pub folder: String,
    pub from: String,
    pub subject: String,
}

#[derive(Clone, Debug)]
pub struct MailSummary {
    pub account_key: String,
    pub account_label: String,
    pub web_url: String,
    pub raw_folder: String,
    pub uid: u32,
    pub date: String,
    pub from: String,
    pub subject: String,
}

#[derive(Clone, Serialize)]
pub struct Status {
    pub kind: u8,
    pub error: Option<String>,
    pub folder_errors: Vec<String>,
    pub accounts: usize,
    pub folders: usize,
    pub last_success: i64,
}

impl Default for Status {
    fn default() -> Self {
        Self { kind: STATUS_CONNECTING, error: None, folder_errors: Vec::new(), accounts: 0, folders: 0, last_success: 0 }
    }
}

pub struct Runtime {
    pub unread: usize,
    pub latest: Vec<MailSummary>,
    pub recent: Vec<MailItem>,
    pub pending_notify: Vec<MailItem>,
}

pub struct App {
    pub cfg_path: PathBuf,
    pub state_path: PathBuf,
    pub cfg: Mutex<Config>,
    pub state: Mutex<PersistedState>,
    pub status: Mutex<Status>,
    pub runtime: Mutex<Runtime>,
    pub gen: AtomicU64,
    pub ctrl_hwnd: AtomicIsize,
}

impl App {
    pub fn new(cfg_path: PathBuf, state_path: PathBuf, cfg: Config, state: PersistedState) -> Arc<Self> {
        Arc::new(Self {
            cfg_path,
            state_path,
            cfg: Mutex::new(cfg),
            state: Mutex::new(state),
            status: Mutex::new(Status::default()),
            runtime: Mutex::new(Runtime {
                unread: 0,
                latest: Vec::new(),
                recent: Vec::new(),
                pending_notify: Vec::new(),
            }),
            gen: AtomicU64::new(0),
            ctrl_hwnd: AtomicIsize::new(0),
        })
    }
}

pub fn post_ui(app: &App, msg: u32) {
    let h = app.ctrl_hwnd.load(Ordering::SeqCst) as HWND;
    if !h.is_null() {
        unsafe {
            PostMessageW(h, msg, 0, 0);
        }
    }
}

pub fn restart_worker(app: &Arc<App>) {
    let gen = app.gen.fetch_add(1, Ordering::SeqCst) + 1;
    {
        let mut s = app.status.lock().unwrap();
        s.kind = STATUS_CONNECTING;
        s.error = None;
        s.folder_errors.clear();
    }
    post_ui(app, WM_APP_STATUS);
    let a = app.clone();
    thread::spawn(move || worker_loop(a, gen));
}

struct WorkerConn {
    cfg: Config,
    key: String,
    label: String,
    session: Option<Session<native_tls::TlsStream<TcpStream>>>,
    first_run: bool,
}

fn worker_loop(app: Arc<App>, gen: u64) {
    let cfg = app.cfg.lock().unwrap().clone();
    let poll = cfg.poll_seconds.clamp(5, 3600);
    let accounts: Vec<Account> = cfg.all_accounts().into_iter().filter(|a| a.is_complete()).collect();
    if accounts.is_empty() {
        report_error(&app, gen, tr("IMAP-сервер не настроен", "IMAP server is not configured").into());
        return;
    }
    if let Some(first) = accounts.first() {
        let prefix = first.key();
        let mut st = app.state.lock().unwrap();
        let legacy_folders: Vec<(String, FolderState)> = st
            .folders
            .iter()
            .filter(|(k, _)| !k.contains('|'))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        let legacy_seen: Vec<(String, i64)> = st
            .seen
            .iter()
            .filter(|(k, _)| k.starts_with("mid:") || k.starts_with("hdr:"))
            .map(|(k, v)| (k.clone(), *v))
            .collect();
        let mut changed = false;
        for (k, v) in legacy_folders {
            let nk = format!("{prefix}{k}");
            if !st.folders.contains_key(&nk) {
                st.folders.insert(nk, v);
                changed = true;
            }
        }
        for (k, v) in legacy_seen {
            let nk = format!("{prefix}{k}");
            if !st.seen.contains_key(&nk) {
                st.seen.insert(nk, v);
                changed = true;
            }
        }
        if changed {
            save_state_quiet(&app, &st);
        }
    }
    let mut conns: Vec<WorkerConn> = accounts
        .into_iter()
        .map(|a| {
            let mut c = cfg.clone();
            c.imap_name = a.name.clone();
            c.imap_host = a.imap_host.clone();
            c.imap_port = a.imap_port;
            c.imap_user = a.imap_user.clone();
            c.imap_password = a.imap_password.clone();
            c.folders = a.folders.clone();
            c.open_url = a.web_url.clone();
            let label = if !a.name.trim().is_empty() {
                a.name.trim().to_string()
            } else if a.imap_user.trim().is_empty() {
                a.imap_host.trim().to_string()
            } else {
                format!("{} ({})", a.imap_user.trim(), a.imap_host.trim())
            };
            let key = a.key();
            let has_state = app
                .state
                .lock()
                .unwrap()
                .folders
                .keys()
                .any(|k| k.starts_with(&key));
            WorkerConn {
                cfg: c,
                key,
                label,
                session: None,
                first_run: !has_state,
            }
        })
        .collect();
    let notifications_on = cfg.notifications && cfg.notify_mode != "off";
    let notify_all = notifications_on && cfg.notify_mode == "all";
    let notify_new = notifications_on && !notify_all;
    let mut notified_all: HashSet<String> = HashSet::new();
    let mut fails: u32 = 0;
    while app.gen.load(Ordering::SeqCst) == gen {
        let mut total_folders = 0usize;
        let mut total_unread = 0usize;
        let mut all_errors: Vec<String> = Vec::new();
        let mut all_latest: Vec<(i64, u32, MailSummary)> = Vec::new();
        let mut ok_count = 0usize;
        let mut last_err: Option<String> = None;
        for c in conns.iter_mut() {
            if app.gen.load(Ordering::SeqCst) != gen {
                return;
            }
            if is_demo_cfg(&c.cfg) {
                let (errors, folders, unread, latest) = demo_poll(&c.cfg, &c.key);
                ok_count += 1;
                total_folders += folders;
                total_unread += unread;
                for e in errors {
                    all_errors.push(format!("{}: {e}", c.label));
                }
                all_latest.extend(latest);
                continue;
            }
            if c.session.is_none() {
                match connect(&c.cfg) {
                    Ok(s) => c.session = Some(s),
                    Err(e) => {
                        let msg = format!("{}: {e}", c.label);
                        all_errors.push(msg.clone());
                        last_err = Some(msg);
                        continue;
                    }
                }
            }
            let res = poll_once(&app, gen, &c.cfg, &c.key, c.session.as_mut().unwrap(), &mut c.first_run, notify_new);
            match res {
                Ok((errors, count, unread, latest)) => {
                    ok_count += 1;
                    total_folders += count;
                    total_unread += unread;
                    for e in errors {
                        all_errors.push(format!("{}: {e}", c.label));
                    }
                    all_latest.extend(latest);
                }
                Err(e) => {
                    if let Some(mut old) = c.session.take() {
                        let _ = old.logout();
                    }
                    let msg = format!("{}: {e}", c.label);
                    all_errors.push(msg.clone());
                    last_err = Some(msg);
                }
            }
        }
        if app.gen.load(Ordering::SeqCst) != gen {
            return;
        }
        if ok_count > 0 {
            fails = 0;
            if notify_all {
                let mut items: Vec<MailItem> = Vec::new();
                for (_, _, m) in &all_latest {
                    let key = format!("{}|{}|{}", m.account_key, m.raw_folder, m.uid);
                    if notified_all.insert(key) {
                        items.push(MailItem {
                            folder: if m.account_label.trim().is_empty() {
                                m.raw_folder.clone()
                            } else {
                                m.account_label.clone()
                            },
                            from: m.from.clone(),
                            subject: m.subject.clone(),
                        });
                    }
                }
                if !items.is_empty() {
                    let mut rt = app.runtime.lock().unwrap();
                    rt.pending_notify.extend(items);
                    drop(rt);
                    post_ui(&app, WM_APP_MAIL);
                }
            }
            all_latest.sort_by(|a, b| (b.0, b.1).cmp(&(a.0, a.1)));
            let latest: Vec<MailSummary> = all_latest
                .into_iter()
                .take(cfg.recent_count.clamp(1, 15))
                .map(|(_, _, m)| m)
                .collect();
            {
                let mut rt = app.runtime.lock().unwrap();
                rt.unread = total_unread;
                rt.latest = latest;
            }
            {
                let mut s = app.status.lock().unwrap();
                s.kind = STATUS_OK;
                s.error = None;
                s.folder_errors = all_errors;
                s.accounts = ok_count;
                s.folders = total_folders;
                s.last_success = unix_now();
            }
            post_ui(&app, WM_APP_STATUS);
        } else {
            fails += 1;
            report_error(&app, gen, last_err.unwrap_or_else(|| tr("нет подключения", "no connection").into()));
        }
        let wait = if ok_count > 0 { poll } else { backoff(poll, fails) };
        if !sleep_interruptible(&app, gen, wait) {
            return;
        }
    }
    for c in conns.iter_mut() {
        if let Some(mut old) = c.session.take() {
            let _ = old.logout();
        }
    }
}

fn backoff(poll: u64, fails: u32) -> u64 {
    poll.saturating_mul(1u64 << fails.min(4)).min(300)
}

fn sleep_interruptible(app: &App, gen: u64, secs: u64) -> bool {
    let mut left = secs.saturating_mul(1000);
    while left > 0 {
        if app.gen.load(Ordering::SeqCst) != gen {
            return false;
        }
        let step = left.min(200);
        thread::sleep(Duration::from_millis(step));
        left -= step;
    }
    app.gen.load(Ordering::SeqCst) == gen
}

fn report_error(app: &App, gen: u64, error: String) {
    if app.gen.load(Ordering::SeqCst) != gen {
        return;
    }
    {
        let mut s = app.status.lock().unwrap();
        s.kind = STATUS_ERROR;
        s.error = Some(error);
        s.folder_errors.clear();
    }
    post_ui(app, WM_APP_STATUS);
}

fn is_demo_cfg(cfg: &Config) -> bool {
    cfg.imap_host.trim().eq_ignore_ascii_case("demo")
}

fn account_display_label(cfg: &Config) -> String {
    let n = cfg.imap_name.trim();
    if !n.is_empty() {
        return n.to_string();
    }
    let u = cfg.imap_user.trim();
    if !u.is_empty() {
        return u.to_string();
    }
    cfg.imap_host.trim().to_string()
}

fn demo_folders() -> Vec<String> {
    let pairs: [(&'static str, &'static str); 30] = [
        ("INBOX", "INBOX"),
        ("Новости", "News"),
        ("Рассылки", "Newsletters"),
        ("Работа", "Work"),
        ("Личное", "Personal"),
        ("Проекты", "Projects"),
        ("Счета", "Invoices"),
        ("Заказы", "Orders"),
        ("Уведомления", "Notifications"),
        ("Путешествия", "Travel"),
        ("Семья", "Family"),
        ("Друзья", "Friends"),
        ("Покупки", "Shopping"),
        ("Банк", "Bank"),
        ("Налоги", "Taxes"),
        ("Отпуск", "Vacation"),
        ("Учёба", "Study"),
        ("Книги", "Books"),
        ("Кино", "Movies"),
        ("Музыка", "Music"),
        ("Спорт", "Sports"),
        ("Здоровье", "Health"),
        ("Авто", "Auto"),
        ("Дом", "Home"),
        ("Дача", "Country house"),
        ("Хобби", "Hobby"),
        ("Архив 2026", "Archive 2026"),
        ("Архив 2025", "Archive 2025"),
        ("Спам-тест", "Spam test"),
        ("Разное", "Misc"),
    ];
    pairs.iter().map(|(ru, en)| tr(ru, en).to_string()).collect()
}

fn demo_poll(cfg: &Config, account_key: &str) -> (Vec<String>, usize, usize, Vec<(i64, u32, MailSummary)>) {
    let label = account_display_label(cfg);
    let web_url = cfg.open_url.trim().to_string();
    let ts_of = |day: u32, hour: i64, min: i64| -> i64 {
        days_from_civil(2026, 12, day) * 86400 + hour * 3600 + min * 60
    };
    let work = cfg.imap_user.trim().to_ascii_lowercase().contains("work");
    let items: [(&str, &str, &str, i64); 4] = if work {
        [
            ("Отдел кадров <hr@company.example>", "График отпусков на 2027 год", "23.12.2026 15:30", ts_of(23, 15, 30)),
            ("Иван Петров <ivan@company.example>", "Правки к договору поставки", "23.12.2026 13:40", ts_of(23, 13, 40)),
            ("Бухгалтерия <buh@company.example>", "Счёт на оплату №118", "22.12.2026 17:15", ts_of(22, 17, 15)),
            ("CRM <crm@company.example>", "Новая заявка с сайта", "22.12.2026 08:50", ts_of(22, 8, 50)),
        ]
    } else {
        [
            ("Магазин «ТехноМир» <sale@technomir.example>", "Скидка 20% на всё до конца недели", "23.12.2026 15:00", ts_of(23, 15, 0)),
            ("Анна Смирнова <anna@example.com>", "План встречи на пятницу", "23.12.2026 14:10", ts_of(23, 14, 10)),
            ("Банк «Северный» <info@bank.example>", "Выписка по счёту за декабрь", "22.12.2026 18:20", ts_of(22, 18, 20)),
            ("Сервис доставки <noreply@delivery.example>", "Ваш заказ №4821 в пути", "22.12.2026 09:30", ts_of(22, 9, 30)),
        ]
    };
    let mut out = Vec::with_capacity(items.len());
    for (i, (from, subject, date, ts)) in items.iter().enumerate() {
        out.push((
            *ts,
            i as u32 + 1,
            MailSummary {
                account_key: account_key.to_string(),
                account_label: label.clone(),
                web_url: web_url.clone(),
                raw_folder: "INBOX".to_string(),
                uid: i as u32 + 1,
                date: date.to_string(),
                from: from.to_string(),
                subject: subject.to_string(),
            },
        ));
    }
    (Vec::new(), demo_folders().len(), items.len(), out)
}

fn connect(cfg: &Config) -> Result<Session<native_tls::TlsStream<TcpStream>>, String> {
    let host = cfg.imap_host.trim();
    if host.is_empty() {
        return Err(tr("не указан IMAP-сервер", "IMAP server not specified").into());
    }
    let addrs: Vec<_> = (host, cfg.imap_port)
        .to_socket_addrs()
        .map_err(|e| format!("DNS {host}: {e}"))?
        .collect();
    let addr = addrs.first().ok_or_else(|| format!("DNS {host}: адрес не найден"))?;
    let tcp = TcpStream::connect_timeout(addr, Duration::from_secs(15))
        .map_err(|e| format!("подключение {host}:{}: {e}", cfg.imap_port))?;
    let _ = tcp.set_read_timeout(Some(Duration::from_secs(60)));
    let _ = tcp.set_write_timeout(Some(Duration::from_secs(30)));
    let connector = TlsConnector::builder().build().map_err(|e| format!("TLS: {e}"))?;
    let tls = connector.connect(host, tcp).map_err(|e| format!("TLS {host}: {e}"))?;
    let client = imap::Client::new(tls);
    client
        .login(cfg.imap_user.trim(), &cfg.imap_password)
        .map_err(|(e, _)| format!("LOGIN: {e}"))
}

#[derive(Clone, Debug)]
struct Folder {
    raw: String,
    name: String,
    all: bool,
}

#[derive(Clone, Debug)]
pub struct FolderEntry {
    pub name: String,
    pub default_excluded: bool,
}

fn folder_flags(n: &imap::types::Name) -> (bool, bool, Vec<String>) {
    let mut noselect = false;
    let mut all = false;
    let mut flags = Vec::new();
    for attr in n.attributes() {
        match attr {
            NameAttribute::NoSelect => noselect = true,
            NameAttribute::Custom(c) => {
                let c = c.to_ascii_lowercase();
                if c == "\\all" {
                    all = true;
                }
                flags.push(c);
            }
            _ => {}
        }
    }
    (noselect, all, flags)
}

fn default_excluded(cfg: &Config, name: &str, flags: &[String]) -> bool {
    flags
        .iter()
        .any(|c| cfg.exclude_flags.iter().any(|f| f.eq_ignore_ascii_case(c)))
        || cfg
            .exclude_names
            .iter()
            .any(|x| x.eq_ignore_ascii_case(name))
}

fn selectable_folders(cfg: &Config, names: &[imap::types::Name]) -> Vec<Folder> {
    let mut folders: Vec<Folder> = Vec::new();
    for n in names.iter() {
        let raw = n.name().to_string();
        let name = imap_utf7_decode(&raw);
        let (noselect, all, flags) = folder_flags(n);
        if noselect {
            continue;
        }
        let include = match &cfg.folders {
            Some(list) => list.iter().any(|x| x == &name),
            None => !default_excluded(cfg, &name, &flags),
        };
        if include {
            folders.push(Folder { raw, name, all });
        }
    }
    folders.sort_by(|a, b| (a.all, a.name.to_lowercase()).cmp(&(b.all, b.name.to_lowercase())));
    folders
}

pub fn fetch_folders(cfg: &Config) -> Result<Vec<FolderEntry>, String> {
    if is_demo_cfg(cfg) {
        return Ok(demo_folders()
            .into_iter()
            .map(|name| FolderEntry { name, default_excluded: false })
            .collect());
    }
    let mut session = connect(cfg)?;
    let names = match session.list(None, Some("*")) {
        Ok(n) => n,
        Err(e) => {
            let _ = session.logout();
            return Err(format!("LIST: {e}"));
        }
    };
    let mut out: Vec<FolderEntry> = Vec::new();
    for n in names.iter() {
        let name = imap_utf7_decode(&n.name().to_string());
        let (noselect, _all, flags) = folder_flags(n);
        if noselect {
            continue;
        }
        out.push(FolderEntry { default_excluded: default_excluded(cfg, &name, &flags), name });
    }
    out.sort_by(|a, b| a.name.to_lowercase().cmp(&b.name.to_lowercase()));
    let _ = session.logout();
    Ok(out)
}

#[derive(Clone, Default, Debug)]
struct HeaderInfo {
    from: String,
    subject: String,
    date: String,
    message_id: String,
}

fn poll_once<T: Read + Write>(
    app: &App,
    gen: u64,
    cfg: &Config,
    state_prefix: &str,
    session: &mut Session<T>,
    first_run: &mut bool,
    notify_new: bool,
) -> Result<(Vec<String>, usize, usize, Vec<(i64, u32, MailSummary)>), String> {
    let names = session.list(None, Some("*")).map_err(|e| format!("LIST: {e}"))?;
    let folders = selectable_folders(cfg, &names);
    let account_key = format!(
        "{}|{}|",
        cfg.imap_host.trim().to_ascii_lowercase(),
        cfg.imap_user.trim().to_ascii_lowercase()
    );
    let web_url = cfg.open_url.trim().to_string();
    let account_label = account_display_label(cfg);

    let now = unix_now();
    let mut errors: Vec<String> = Vec::new();
    let mut opened = 0usize;
    let mut opened_folders: Vec<&Folder> = Vec::new();

    for f in &folders {
        if app.gen.load(Ordering::SeqCst) != gen {
            return Ok((Vec::new(), folders.len(), 0, Vec::new()));
        }
        let mb = match session.examine(&f.raw) {
            Ok(m) => m,
            Err(e) => {
                errors.push(format!("{}: {e}", f.name));
                continue;
            }
        };
        opened += 1;
        opened_folders.push(f);
        let uidv = mb.uid_validity.unwrap_or(0);
        let uidnext = mb.uid_next.unwrap_or(0);
        let skey = format!("{state_prefix}{}", f.raw);
        let st = { app.state.lock().unwrap().folders.get(&skey).cloned() };

        let baseline_last = |session: &mut Session<T>| -> Result<u32, String> {
            if uidnext > 0 {
                Ok(uidnext - 1)
            } else {
                Ok(session
                    .uid_search("ALL")
                    .map_err(|e| format!("SEARCH {}: {e}", f.name))?
                    .into_iter()
                    .max()
                    .unwrap_or(0))
            }
        };
        let silent_baseline = match &st {
            Some(s) => s.uid_validity != uidv,
            None => *first_run,
        };
        if silent_baseline {
            let last = baseline_last(session)?;
            let mut state = app.state.lock().unwrap();
            if app.gen.load(Ordering::SeqCst) != gen {
                return Ok((Vec::new(), folders.len(), 0, Vec::new()));
            }
            state.folders.insert(skey, FolderState { uid_validity: uidv, last_uid: last });
            save_state_quiet(app, &state);
            continue;
        }
        if st.is_none() {
            // New folder that appeared after the initial baseline: catch recent arrivals.
            let query = format!("SINCE {}", imap_date_days_ago(1));
            let mut uids: Vec<u32> = session
                .uid_search(&query)
                .map_err(|e| format!("SEARCH {}: {e}", f.name))?
                .into_iter()
                .collect();
            uids.sort_unstable();
            let batch: Vec<u32> = uids.iter().copied().take(MAX_BATCH).collect();
            let infos = fetch_infos(session, &batch)?;
            let last = (if uidnext > 0 { uidnext - 1 } else { 0 }).max(uids.iter().copied().max().unwrap_or(0));
            if !commit_folder(app, gen, state_prefix, f, uidv, last, infos, now, notify_new) {
                return Ok((Vec::new(), folders.len(), 0, Vec::new()));
            }
            continue;
        }

        let last = st.unwrap().last_uid;
        let query = format!("UID {}:*", last.saturating_add(1));
        let mut cand: Vec<u32> = session
            .uid_search(&query)
            .map_err(|e| format!("SEARCH {}: {e}", f.name))?
            .into_iter()
            .filter(|u| *u > last)
            .collect();
        cand.sort_unstable();
        if cand.is_empty() {
            continue;
        }
        let batch: Vec<u32> = cand.iter().copied().take(MAX_BATCH).collect();
        let infos = fetch_infos(session, &batch)?;
        let new_last = *batch.last().unwrap_or(&last);
        if !commit_folder(app, gen, state_prefix, f, uidv, new_last, infos, now, notify_new) {
            return Ok((Vec::new(), folders.len(), 0, Vec::new()));
        }
    }

    if !errors.is_empty() {
        if let Err(e) = session.noop() {
            return Err(if lang_en() {
                format!("connection lost: {e}")
            } else {
                format!("соединение потеряно: {e}")
            });
        }
    }
    if opened == 0 && !folders.is_empty() {
        return Err(if lang_en() {
            format!("failed to open folders: {}", errors.join("; "))
        } else {
            format!("не удалось открыть папки: {}", errors.join("; "))
        });
    }
    let limit = cfg.recent_count.clamp(1, 15);
    let mut unread_total = 0usize;
    let mut all_latest: Vec<(i64, u32, MailSummary)> = Vec::new();
    for f in &opened_folders {
        if app.gen.load(Ordering::SeqCst) != gen {
            return Ok((Vec::new(), folders.len(), 0, Vec::new()));
        }
        match session.examine(&f.raw) {
            Ok(_) => {
                match session.uid_search("UNSEEN") {
                    Ok(set) => {
                        let mut uids: Vec<u32> = set.into_iter().collect();
                        unread_total += uids.len();
                        uids.sort_unstable();
                        let start = uids.len().saturating_sub(limit);
                        let batch: Vec<u32> = uids[start..].to_vec();
                        if !batch.is_empty() {
                            if let Ok(infos) = fetch_infos(session, &batch) {
                                for (uid, info) in infos {
                                    let (ts, date) = parse_mail_date(&info.date);
                                    all_latest.push((
                                        ts,
                                        uid,
                                        MailSummary {
                                            account_key: account_key.clone(),
                                            account_label: account_label.clone(),
                                            web_url: web_url.clone(),
                                            raw_folder: f.raw.clone(),
                                            uid,
                                            date,
                                            from: info.from,
                                            subject: info.subject,
                                        },
                                    ));
                                }
                            }
                        }
                    }
                    Err(e) => errors.push(format!("{}: UNSEEN: {e}", f.name)),
                }
            }
            Err(e) => errors.push(format!("{}: {e}", f.name)),
        }
    }
    *first_run = false;
    Ok((errors, folders.len(), unread_total, all_latest))
}

pub fn mark_read(cfg: &Config, raw_folder: &str, uid: u32) -> Result<(), String> {
    if is_demo_cfg(cfg) {
        return Ok(());
    }
    let mut session = connect(cfg)?;
    let res = (|| -> Result<(), String> {
        session.select(raw_folder).map_err(|e| format!("SELECT: {e}"))?;
        session
            .uid_store(uid.to_string(), "+FLAGS (\\Seen)")
            .map_err(|e| format!("STORE: {e}"))?;
        Ok(())
    })();
    let _ = session.logout();
    res
}

pub fn delete_message(cfg: &Config, raw_folder: &str, uid: u32) -> Result<(), String> {
    if is_demo_cfg(cfg) {
        return Ok(());
    }
    let mut session = connect(cfg)?;
    let res = (|| -> Result<(), String> {
        let uid_s = uid.to_string();
        let names = session.list(None, Some("*")).map_err(|e| format!("LIST: {e}"))?;
        let mut trash: Option<String> = None;
        for n in names.iter() {
            let raw = n.name().to_string();
            if raw == raw_folder {
                continue;
            }
            let name = imap_utf7_decode(&raw);
            let special = n
                .attributes()
                .iter()
                .any(|a| matches!(a, NameAttribute::Custom(c) if c.eq_ignore_ascii_case("\\Trash")));
            let lname = name.to_lowercase();
            let by_name = matches!(
                lname.as_str(),
                "trash" | "корзина" | "удалённые" | "удаленные" | "deleted messages" | "deleted items"
            );
            if special || by_name {
                trash = Some(raw);
                break;
            }
        }
        session.select(raw_folder).map_err(|e| format!("SELECT: {e}"))?;
        if let Some(tr) = trash {
            session.uid_copy(&uid_s, &tr).map_err(|e| format!("COPY: {e}"))?;
        }
        session
            .uid_store(&uid_s, "+FLAGS (\\Deleted)")
            .map_err(|e| format!("STORE: {e}"))?;
        if session.uid_expunge(&uid_s).is_err() {
            session.expunge().map_err(|e| format!("EXPUNGE: {e}"))?;
        }
        Ok(())
    })();
    let _ = session.logout();
    res
}

fn fetch_infos<T: Read + Write>(session: &mut Session<T>, uids: &[u32]) -> Result<Vec<(u32, HeaderInfo)>, String> {
    if uids.is_empty() {
        return Ok(Vec::new());
    }
    let set = uids.iter().map(|u| u.to_string()).collect::<Vec<_>>().join(",");
    let fetches = session
        .uid_fetch(&set, "(BODY.PEEK[HEADER.FIELDS (FROM SUBJECT DATE MESSAGE-ID)])")
        .map_err(|e| format!("FETCH: {e}"))?;
    let mut by_uid: HashMap<u32, HeaderInfo> = HashMap::new();
    for f in fetches.iter() {
        if let Some(uid) = f.uid {
            by_uid.insert(uid, parse_header_info(f.header().unwrap_or(&[])));
        }
    }
    Ok(uids.iter().filter_map(|u| by_uid.remove(u).map(|h| (*u, h))).collect())
}

#[allow(clippy::too_many_arguments)]
fn commit_folder(
    app: &App,
    gen: u64,
    state_prefix: &str,
    folder: &Folder,
    uidv: u32,
    last_uid: u32,
    infos: Vec<(u32, HeaderInfo)>,
    now: i64,
    notify_new: bool,
) -> bool {
    let mut state = app.state.lock().unwrap();
    if app.gen.load(Ordering::SeqCst) != gen {
        return false;
    }
    let mut msgs: Vec<MailItem> = Vec::new();
    for (_uid, info) in infos {
        let key = format!("{state_prefix}{}", dedup_key(&info));
        if state.seen.contains_key(&key) {
            continue;
        }
        state.seen.insert(key, now);
        msgs.push(MailItem { folder: folder.name.clone(), from: info.from, subject: info.subject });
    }
    state
        .folders
        .insert(format!("{state_prefix}{}", folder.raw), FolderState { uid_validity: uidv, last_uid });
    if !msgs.is_empty() {
        deliver(app, gen, msgs, notify_new);
    }
    prune_seen(&mut state.seen, now);
    save_state_quiet(app, &state);
    true
}

fn save_state_quiet(app: &App, state: &PersistedState) {
    if let Err(e) = save_state(&app.state_path, state) {
        eprintln!("state.json: {e}");
    }
}

fn prune_seen(seen: &mut HashMap<String, i64>, now: i64) {
    seen.retain(|_, ts| *ts >= now - SEEN_MAX_AGE);
    if seen.len() > SEEN_MAX_COUNT {
        let mut items: Vec<(String, i64)> = seen.iter().map(|(k, v)| (k.clone(), *v)).collect();
        items.sort_by_key(|(_, ts)| *ts);
        let keep: HashSet<String> = items.split_off(items.len() - SEEN_MAX_COUNT).into_iter().map(|(k, _)| k).collect();
        seen.retain(|k, _| keep.contains(k));
    }
}

fn deliver(app: &App, gen: u64, msgs: Vec<MailItem>, notify_new: bool) {
    let mut rt = app.runtime.lock().unwrap();
    if app.gen.load(Ordering::SeqCst) != gen {
        return;
    }
    for m in &msgs {
        rt.recent.insert(0, m.clone());
    }
    rt.recent.truncate(20);
    if notify_new {
        rt.pending_notify.extend(msgs);
    }
    drop(rt);
    post_ui(app, WM_APP_MAIL);
}

fn dedup_key(info: &HeaderInfo) -> String {
    if !info.message_id.is_empty() {
        format!("mid:{}", info.message_id.to_ascii_lowercase())
    } else {
        format!("hdr:{}|{}|{}", info.from, info.subject, info.date)
    }
}

fn flush_header(fields: &mut HashMap<String, Vec<u8>>, name: &mut String, val: &mut Vec<u8>) {
    let n = std::mem::take(name);
    let v = std::mem::take(val);
    if !n.is_empty() {
        fields.entry(n).or_insert(v);
    }
}

fn parse_header_info(raw: &[u8]) -> HeaderInfo {
    let mut fields: HashMap<String, Vec<u8>> = HashMap::new();
    let mut cur_name = String::new();
    let mut cur_val: Vec<u8> = Vec::new();
    let mut started = false;
    for line in raw.split(|&b| b == b'\n') {
        let line = if line.last() == Some(&b'\r') { &line[..line.len() - 1] } else { line };
        if line.is_empty() {
            if started {
                flush_header(&mut fields, &mut cur_name, &mut cur_val);
            }
            break;
        }
        if line[0] == b' ' || line[0] == b'\t' {
            if started {
                cur_val.push(b' ');
                cur_val.extend_from_slice(trim_ascii(line));
            }
            continue;
        }
        if started {
            flush_header(&mut fields, &mut cur_name, &mut cur_val);
            started = false;
        }
        if let Some(pos) = line.iter().position(|&b| b == b':') {
            cur_name = String::from_utf8_lossy(&line[..pos]).trim().to_ascii_lowercase();
            cur_val = trim_ascii(&line[pos + 1..]).to_vec();
            started = true;
        }
    }
    if started {
        flush_header(&mut fields, &mut cur_name, &mut cur_val);
    }
    let text = |name: &str| -> String {
        fields.get(name).map(|v| collapse_ws(&decode_header(v))).unwrap_or_default()
    };
    HeaderInfo {
        from: {
            let v = text("from");
            if v.is_empty() { tr("(без отправителя)", "(no sender)").into() } else { v }
        },
        subject: {
            let v = text("subject");
            if v.is_empty() { tr("(без темы)", "(no subject)").into() } else { v }
        },
        date: text("date"),
        message_id: text("message-id"),
    }
}

fn trim_ascii(mut b: &[u8]) -> &[u8] {
    while let Some((first, rest)) = b.split_first() {
        if first.is_ascii_whitespace() {
            b = rest;
        } else {
            break;
        }
    }
    while let Some((last, rest)) = b.split_last() {
        if last.is_ascii_whitespace() {
            b = rest;
        } else {
            break;
        }
    }
    b
}

fn collapse_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn find_sub(hay: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || hay.len() < needle.len() {
        return None;
    }
    hay.windows(needle.len()).position(|w| w == needle)
}

fn decode_header(raw: &[u8]) -> String {
    let mut out = String::new();
    let mut i = 0usize;
    while i < raw.len() {
        if raw[i..].starts_with(b"=?") {
            if let Some((decoded, used)) = decode_encoded_word(&raw[i..]) {
                out.push_str(&decoded);
                i += used;
                // Whitespace between adjacent encoded words is not displayed (RFC 2047).
                let mut j = i;
                while j < raw.len() && (raw[j] == b' ' || raw[j] == b'\t') {
                    j += 1;
                }
                if j > i && raw[j..].starts_with(b"=?") && decode_encoded_word(&raw[j..]).is_some() {
                    i = j;
                }
                continue;
            }
        }
        let start = i;
        i += 1;
        while i < raw.len() && !raw[i..].starts_with(b"=?") {
            i += 1;
        }
        out.push_str(&decode_plain(&raw[start..i]));
    }
    out
}

fn decode_plain(bytes: &[u8]) -> String {
    match std::str::from_utf8(bytes) {
        Ok(s) => s.to_string(),
        Err(_) => {
            let (cow, _, _) = encoding_rs::WINDOWS_1251.decode(bytes);
            cow.into_owned()
        }
    }
}

fn decode_charset(bytes: &[u8], charset: &str) -> String {
    let label = charset.trim().trim_matches('"');
    if let Some(enc) = encoding_rs::Encoding::for_label(label.as_bytes()) {
        let (cow, _, _) = enc.decode(bytes);
        cow.into_owned()
    } else {
        decode_plain(bytes)
    }
}

fn decode_encoded_word(input: &[u8]) -> Option<(String, usize)> {
    if !input.starts_with(b"=?") {
        return None;
    }
    let q1 = find_sub(&input[2..], b"?")? + 2;
    let q2 = find_sub(&input[q1 + 1..], b"?")? + q1 + 1;
    let end = find_sub(&input[q2 + 1..], b"?=")? + q2 + 1;
    let charset = std::str::from_utf8(&input[2..q1]).ok()?;
    let enc = input[q1 + 1..q2].to_ascii_uppercase();
    let text = &input[q2 + 1..end];
    let decoded = match enc.as_slice() {
        b"B" => base64::engine::general_purpose::STANDARD.decode(text).ok()?,
        b"Q" => decode_q(text),
        _ => return None,
    };
    if decoded.is_empty() && !text.is_empty() {
        return None;
    }
    Some((decode_charset(&decoded, charset), end + 2))
}

fn decode_q(text: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(text.len());
    let mut i = 0usize;
    while i < text.len() {
        match text[i] {
            b'_' => {
                out.push(b' ');
                i += 1;
            }
            b'=' if i + 2 < text.len() => {
                let hi = (text[i + 1] as char).to_digit(16);
                let lo = (text[i + 2] as char).to_digit(16);
                if let (Some(h), Some(l)) = (hi, lo) {
                    out.push(((h << 4) | l) as u8);
                    i += 3;
                } else {
                    out.push(text[i]);
                    i += 1;
                }
            }
            b => {
                out.push(b);
                i += 1;
            }
        }
    }
    out
}

/// Decode IMAP modified UTF-7 folder names for display.
pub fn imap_utf7_decode(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = String::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] != b'&' {
            let start = i;
            while i < bytes.len() && bytes[i] != b'&' {
                i += 1;
            }
            out.push_str(&String::from_utf8_lossy(&bytes[start..i]));
            continue;
        }
        let Some(j) = bytes[i + 1..].iter().position(|&b| b == b'-').map(|p| p + i + 1) else {
            out.push('&');
            i += 1;
            continue;
        };
        if j == i + 1 {
            out.push('&');
        } else {
            let chunk: String = bytes[i + 1..j]
                .iter()
                .map(|&b| if b == b',' { '/' } else { b as char })
                .collect();
            let mut padded = chunk;
            while padded.len() % 4 != 0 {
                padded.push('=');
            }
            match base64::engine::general_purpose::STANDARD.decode(padded.as_bytes()) {
                Ok(raw) => {
                    let mut units = Vec::with_capacity(raw.len() / 2);
                    for pair in raw.chunks_exact(2) {
                        units.push(u16::from_be_bytes([pair[0], pair[1]]));
                    }
                    out.push_str(&String::from_utf16_lossy(&units));
                }
                Err(_) => out.push_str(&String::from_utf8_lossy(&bytes[i..=j])),
            }
        }
        i = j + 1;
    }
    out
}

fn imap_date_days_ago(days_ago: i64) -> String {
    let days = unix_now().div_euclid(86400) - days_ago;
    let z = days + 719468;
    let era = if z >= 0 { z } else { z - 146096 } / 146097;
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if m <= 2 { y + 1 } else { y };
    const MONTHS: [&str; 12] = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];
    format!("{:02}-{}-{:04}", d, MONTHS[(m - 1) as usize], y)
}

fn month_num(tok: &str) -> Option<u32> {
    match tok.get(..3)?.to_ascii_lowercase().as_str() {
        "jan" => Some(1),
        "feb" => Some(2),
        "mar" => Some(3),
        "apr" => Some(4),
        "may" => Some(5),
        "jun" => Some(6),
        "jul" => Some(7),
        "aug" => Some(8),
        "sep" => Some(9),
        "oct" => Some(10),
        "nov" => Some(11),
        "dec" => Some(12),
        _ => None,
    }
}

fn days_from_civil(y: i64, m: u32, d: u32) -> i64 {
    let y = y - if m <= 2 { 1 } else { 0 };
    let era = if y >= 0 { y } else { y - 399 } / 400;
    let yoe = y - era * 400;
    let mp = m as i64 + if m > 2 { -3 } else { 9 };
    let doy = (153 * mp + 2) / 5 + d as i64 - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146097 + doe - 719468
}

fn parse_mail_date(raw: &str) -> (i64, String) {
    let toks: Vec<&str> = raw.split_whitespace().collect();
    for (i, tok) in toks.iter().enumerate() {
        let Some(mon) = month_num(tok) else {
            continue;
        };
        if i == 0 || i + 2 >= toks.len() {
            continue;
        }
        let Ok(day) = toks[i - 1].trim_end_matches(',').parse::<u32>() else {
            continue;
        };
        let Ok(year) = toks[i + 1].parse::<i64>() else {
            continue;
        };
        let mut hm = toks[i + 2].split(':');
        let (Some(h), Some(mi)) = (
            hm.next().and_then(|x| x.parse::<u32>().ok()),
            hm.next().and_then(|x| x.parse::<u32>().ok()),
        ) else {
            continue;
        };
        let ts = days_from_civil(year, mon, day) * 86400 + (h as i64) * 3600 + (mi as i64) * 60;
        return (ts, format!("{:02}.{:02}.{:04} {:02}:{:02}", day, mon, year, h, mi));
    }
    let fallback: String = raw.trim().chars().take(24).collect();
    (0, fallback)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mail_date_format() {
        assert_eq!(parse_mail_date("Wed, 25 Dec 2026 14:30:00 +0300").1, "25.12.2026 14:30");
        assert_eq!(parse_mail_date("5 Jan 2026 09:05:00 +0000").1, "05.01.2026 09:05");
    }

    #[test]
    fn mutf7_roundtrip() {
        assert_eq!(imap_utf7_decode("INBOX"), "INBOX");
        assert_eq!(imap_utf7_decode("&BB4EQgQ,BEAEMAQyBDsENQQ9BD0ESwQ1-"), "Отправленные");
        assert_eq!(imap_utf7_decode("&AOk-"), "é");
        assert_eq!(imap_utf7_decode("A&-B"), "A&B");
        assert_eq!(imap_utf7_decode("&"), "&");
    }

    #[test]
    fn header_rfc2047_and_folding() {
        let raw = b"From: =?UTF-8?B?0JjQstCw0L0g0JjQstCw0L3QvtCy?= <i@example.com>\r\nSubject: =?utf-8?Q?=D0=9F=D1=80=D0=B8=D0=B2=D0=B5=D1=82?=\r\n =?utf-8?B?INC80LjRgA==?=\r\nMessage-ID: <abc@x>\r\nDate: Fri, 25 Dec 2026 10:00:00 +0300\r\n\r\nbody";
        let info = parse_header_info(raw);
        assert_eq!(info.from, "Иван Иванов <i@example.com>");
        assert_eq!(info.subject, "Привет мир");
        assert_eq!(info.message_id, "<abc@x>");
        assert_eq!(info.date, "Fri, 25 Dec 2026 10:00:00 +0300");
        assert_eq!(dedup_key(&info), "mid:<abc@x>");
    }

    #[test]
    fn header_cp1251_and_empty() {
        let raw = b"Subject: \xcf\xf0\xe8\xe2\xe5\xf2\r\n\r\n";
        let info = parse_header_info(raw);
        assert_eq!(info.subject, "Привет");
        assert_eq!(info.from, "(без отправителя)");
        assert_eq!(info.date, "");
    }

    #[test]
    fn qp_and_bad_encoding() {
        assert_eq!(decode_header(b"=?utf-8?Q?hello_world=21?="), "hello world!");
        assert_eq!(decode_header(b"=?unknown-charset?B?aGVsbG8=?="), "hello");
        assert_eq!(decode_header(b"plain =?broken?="), "plain =?broken?=");
    }
}
