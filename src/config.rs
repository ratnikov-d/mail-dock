use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};

pub const ANCHORS: [(&str, &str); 6] = [
    ("work-tl", "Рабочий стол: слева сверху"),
    ("work-tr", "Рабочий стол: справа сверху"),
    ("work-bl", "Рабочий стол: слева снизу"),
    ("work-br", "Рабочий стол: справа снизу (над панелью задач)"),
    ("task-l", "Панель задач: слева"),
    ("task-r", "Панель задач: перед треем"),
];

#[derive(Clone, Serialize, Deserialize, Debug)]
#[serde(default)]
pub struct Config {
    pub imap_host: String,
    pub imap_port: u16,
    pub imap_user: String,
    pub imap_password: String,
    pub poll_seconds: u64,
    pub open_url: String,
    pub click_action: String,
    pub anchor: String,
    pub theme: String,
    pub show_widget: bool,
    pub autostart: bool,
    pub exclude_flags: Vec<String>,
    pub exclude_names: Vec<String>,
    pub folders: Option<Vec<String>>,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            imap_host: String::new(),
            imap_port: 993,
            imap_user: String::new(),
            imap_password: String::new(),
            poll_seconds: 20,
            open_url: String::new(),
            click_action: "auto".into(),
            anchor: "work-br".into(),
            theme: "auto".into(),
            show_widget: true,
            autostart: false,
            exclude_flags: vec!["\\Sent".into(), "\\Drafts".into(), "\\Trash".into()],
            exclude_names: Vec::new(),
            folders: None,
        }
    }
}

impl Config {
    pub fn is_configured(&self) -> bool {
        !self.imap_host.trim().is_empty()
            && !self.imap_user.trim().is_empty()
            && !self.imap_password.is_empty()
    }
}

#[derive(Clone, Serialize, Deserialize, Debug, Default)]
pub struct FolderState {
    #[serde(default)]
    pub uid_validity: u32,
    #[serde(default)]
    pub last_uid: u32,
}

#[derive(Clone, Serialize, Deserialize, Debug, Default)]
#[serde(default)]
pub struct PersistedState {
    pub folders: HashMap<String, FolderState>,
    pub seen: HashMap<String, i64>,
}

pub fn app_dir() -> PathBuf {
    if let Ok(appdata) = std::env::var("APPDATA") {
        if !appdata.is_empty() {
            return PathBuf::from(appdata).join("MailDock");
        }
    }
    std::env::current_exe()
        .ok()
        .and_then(|p| p.parent().map(|p| p.to_path_buf()))
        .unwrap_or_else(|| PathBuf::from("."))
}

pub fn load_config(path: &Path) -> (Config, bool) {
    if !path.exists() {
        return (Config::default(), false);
    }
    match fs::read_to_string(path) {
        Ok(text) => match serde_json::from_str::<Config>(&text) {
            Ok(cfg) => (cfg, true),
            Err(e) => {
                eprintln!("config.json: {e}");
                (Config::default(), false)
            }
        },
        Err(e) => {
            eprintln!("config.json: {e}");
            (Config::default(), false)
        }
    }
}

fn write_atomic(path: &Path, text: &str) -> Result<(), String> {
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    }
    let tmp = path.with_extension("json.tmp");
    fs::write(&tmp, text).map_err(|e| e.to_string())?;
    fs::rename(&tmp, path).map_err(|e| e.to_string())
}

pub fn save_config(path: &Path, cfg: &Config) -> Result<(), String> {
    let text = serde_json::to_string_pretty(cfg).map_err(|e| e.to_string())?;
    write_atomic(path, &text)
}

pub fn save_state(path: &Path, state: &PersistedState) -> Result<(), String> {
    let text = serde_json::to_string_pretty(state).map_err(|e| e.to_string())?;
    write_atomic(path, &text)
}

pub fn load_state(path: &Path) -> (PersistedState, bool) {
    if !path.exists() {
        return (PersistedState::default(), false);
    }
    match fs::read_to_string(path)
        .ok()
        .and_then(|t| serde_json::from_str::<PersistedState>(&t).ok())
    {
        Some(st) => (st, true),
        None => {
            let backup = path.with_extension(format!("corrupt-{}.json", unix_now()));
            let _ = fs::rename(path, backup);
            (PersistedState::default(), false)
        }
    }
}

pub fn unix_now() -> i64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0)
}
