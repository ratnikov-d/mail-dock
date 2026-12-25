#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]

mod config;
mod mail;

use config::{app_dir, load_config, load_state, save_config, save_state, Config, ANCHORS};
use mail::{
    fetch_folders, restart_worker, App, FolderEntry, MailItem, STATUS_CONNECTING, STATUS_ERROR,
    STATUS_OK, WM_APP_MAIL, WM_APP_STATUS,
};
use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::ffi::c_void;
use std::mem::{size_of, zeroed};
use std::os::windows::process::CommandExt;
use std::ptr::{null, null_mut};
use std::sync::atomic::{AtomicIsize, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant};
use windows_sys::Win32::Foundation::*;
use windows_sys::Win32::Graphics::Dwm::*;
use windows_sys::Win32::Graphics::Gdi::*;
use windows_sys::Win32::System::LibraryLoader::*;
use windows_sys::Win32::System::Registry::*;
use windows_sys::Win32::System::Threading::*;
use windows_sys::Win32::UI::Controls::*;
use windows_sys::Win32::UI::HiDpi::*;
use windows_sys::Win32::UI::Input::KeyboardAndMouse::*;
use windows_sys::Win32::UI::Shell::*;
use windows_sys::Win32::UI::WindowsAndMessaging::*;

const WM_TRAY: u32 = 0x8010;
const WM_APP_FOLDERS: u32 = 0x8003;
const TRAY_ID: u32 = 1;
const TIMER_WATCHDOG: usize = 1;
const TIMER_NOTIFY: usize = 2;

const ID_OPEN: u32 = 101;
const ID_SETTINGS: u32 = 102;
const ID_TOGGLE_WIDGET: u32 = 103;
const ID_CHECK_NOW: u32 = 104;
const ID_AUTOSTART: u32 = 105;
const ID_EXIT: u32 = 106;

const ID_HOST: usize = 201;
const ID_PORT: usize = 202;
const ID_USER: usize = 203;
const ID_PASS: usize = 204;
const ID_POLL: usize = 205;
const ID_URL: usize = 207;
const ID_SAVE: usize = 211;
const ID_CANCEL: usize = 212;
const ID_FETCH: usize = 213;

const CLICK_ACTIONS: [(&str, &str); 3] = [
    ("site", "Открывать сайт"),
    ("settings", "Открывать настройки"),
    ("none", "Ничего не делать"),
];

const SW: i32 = 640;
const SH: i32 = 908;

const CLASS_CTRL: &str = "MailDockController";
const CLASS_WIDGET: &str = "MailDockWidget";
const CLASS_SETTINGS: &str = "MailDockSettings";

static CORE: OnceLock<Arc<App>> = OnceLock::new();
static DPI: AtomicIsize = AtomicIsize::new(96);
static CTRL: AtomicIsize = AtomicIsize::new(0);
static WIDGET: AtomicIsize = AtomicIsize::new(0);
static SETTINGS: AtomicIsize = AtomicIsize::new(0);
static TRAY_HICON: AtomicIsize = AtomicIsize::new(0);
static SETTINGS_FONT: AtomicIsize = AtomicIsize::new(0);
static THEME: OnceLock<Mutex<Theme>> = OnceLock::new();
static BRUSH_FIELD_LIGHT: OnceLock<isize> = OnceLock::new();
static BRUSH_FIELD_DARK: OnceLock<isize> = OnceLock::new();
static BRUSH_MENU_LIGHT: OnceLock<isize> = OnceLock::new();
static BRUSH_MENU_DARK: OnceLock<isize> = OnceLock::new();
static BRUSH_BG_LIGHT: OnceLock<isize> = OnceLock::new();
static BRUSH_BG_DARK: OnceLock<isize> = OnceLock::new();
static FOLDER_RESULT: OnceLock<Mutex<Option<(u64, Result<Vec<FolderEntry>, String>)>>> = OnceLock::new();
static FOLDER_FETCH_GEN: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Copy)]
struct Theme {
    dark: bool,
    bg: COLORREF,
    card: COLORREF,
    field: COLORREF,
    border: COLORREF,
    text: COLORREF,
    muted: COLORREF,
    accent: COLORREF,
    accent_pressed: COLORREF,
    green: COLORREF,
    amber: COLORREF,
}

fn theme_for(dark: bool) -> Theme {
    if dark {
        Theme {
            dark: true,
            bg: rgb(13, 13, 15),
            card: rgb(22, 22, 24),
            field: rgb(31, 31, 35),
            border: rgb(46, 46, 52),
            text: rgb(245, 245, 247),
            muted: rgb(150, 150, 160),
            accent: rgb(59, 130, 246),
            accent_pressed: rgb(37, 99, 235),
            green: rgb(74, 222, 128),
            amber: rgb(251, 191, 36),
        }
    } else {
        Theme {
            dark: false,
            bg: rgb(245, 246, 250),
            card: rgb(255, 255, 255),
            field: rgb(248, 249, 252),
            border: rgb(226, 229, 237),
            text: rgb(20, 22, 28),
            muted: rgb(108, 116, 130),
            accent: rgb(37, 99, 235),
            accent_pressed: rgb(29, 78, 216),
            green: rgb(22, 163, 74),
            amber: rgb(217, 119, 6),
        }
    }
}

fn theme() -> Theme {
    *THEME.get_or_init(|| Mutex::new(theme_for(false))).lock().unwrap()
}

#[derive(Clone, Copy)]
struct TaskbarLook {
    bg: COLORREF,
    dark: bool,
    fg: COLORREF,
    green: COLORREF,
    muted: COLORREF,
    amber: COLORREF,
}

#[derive(Default)]
struct Drag {
    down: bool,
    moved: bool,
    start_x: i32,
    start_y: i32,
    win_x: i32,
    win_y: i32,
}

#[derive(Clone, Default)]
struct SForm {
    show: bool,
    autostart: bool,
    anchor_idx: usize,
    focus: usize,
    theme_idx: u8,
    click_idx: usize,
    folders: Vec<FolderEntry>,
    checked: Vec<bool>,
    folders_loaded: bool,
    folder_loading: bool,
    folder_error: Option<String>,
    folder_page: usize,
}

#[derive(Clone)]
struct MenuEntry {
    text: String,
    checked: bool,
    separator: bool,
}

struct PopupMenu {
    menu: HMENU,
    entries: Vec<Box<MenuEntry>>,
}

#[repr(C)]
struct MeasureItemStruct {
    ctl_type: u32,
    ctl_id: u32,
    item_id: u32,
    item_width: u32,
    item_height: u32,
    item_data: usize,
}

thread_local! {
    static DRAG: RefCell<Drag> = RefCell::new(Drag::default());
    static NOTIFY_QUEUE: RefCell<VecDeque<MailItem>> = RefCell::new(VecDeque::new());
    static HIDDEN_FS: Cell<bool> = Cell::new(false);
    static LAST_ERROR_SHOWN: RefCell<Option<String>> = RefCell::new(None);
    static SFORM: RefCell<SForm> = RefCell::new(SForm::default());
    static LAST_STATUS_LINE: RefCell<String> = RefCell::new(String::new());
    static LAST_CLICK: RefCell<Option<Instant>> = RefCell::new(None);
}

#[repr(C)]
struct DrawItemStruct {
    ctl_type: u32,
    ctl_id: u32,
    item_id: u32,
    item_action: u32,
    item_state: u32,
    hwnd_item: HWND,
    hdc: HDC,
    rc_item: RECT,
    item_data: usize,
}

fn core() -> &'static Arc<App> {
    CORE.get().unwrap()
}

fn dpi() -> i32 {
    DPI.load(Ordering::SeqCst) as i32
}

fn px(v: i32) -> i32 {
    (v * dpi() + 48) / 96
}

fn wide(s: &str) -> Vec<u16> {
    s.encode_utf16().chain(std::iter::once(0)).collect()
}

fn rgb(r: u8, g: u8, b: u8) -> COLORREF {
    r as u32 | ((g as u32) << 8) | ((b as u32) << 16)
}

fn hwnd_from(v: isize) -> HWND {
    v as HWND
}

fn widget_hwnd() -> HWND {
    hwnd_from(WIDGET.load(Ordering::SeqCst))
}

fn ctrl_hwnd() -> HWND {
    hwnd_from(CTRL.load(Ordering::SeqCst))
}

fn settings_hwnd() -> HWND {
    hwnd_from(SETTINGS.load(Ordering::SeqCst))
}

fn luma(c: COLORREF) -> u32 {
    let r = c & 0xFF;
    let g = (c >> 8) & 0xFF;
    let b = (c >> 16) & 0xFF;
    (r * 299 + g * 587 + b * 114) / 1000
}

fn reg_dword(name: &str) -> Option<u32> {
    let sub = wide(r"Software\Microsoft\Windows\CurrentVersion\Themes\Personalize");
    let val = wide(name);
    let mut data: u32 = 0;
    let mut size: u32 = 4;
    let r = unsafe {
        RegGetValueW(
            HKEY_CURRENT_USER,
            sub.as_ptr(),
            val.as_ptr(),
            RRF_RT_REG_DWORD,
            null_mut(),
            &mut data as *mut u32 as *mut c_void,
            &mut size,
        )
    };
    if r == 0 && size == 4 {
        Some(data)
    } else {
        None
    }
}

fn sample_taskbar_color() -> Option<COLORREF> {
    unsafe {
        let tray = tray_window();
        if tray.is_null() {
            return None;
        }
        let mut tr: RECT = zeroed();
        if GetWindowRect(tray, &mut tr) == 0 {
            return None;
        }
        let rebar = FindWindowExW(tray, null_mut(), wide("ReBarWindow32").as_ptr(), null());
        let mut r: RECT = zeroed();
        if rebar.is_null() || GetWindowRect(rebar, &mut r) == 0 {
            return None;
        }
        let horizontal = (tr.right - tr.left) >= (tr.bottom - tr.top);
        let (x, y) = if horizontal {
            ((r.right + tr.right) / 2, (tr.top + tr.bottom) / 2)
        } else {
            ((tr.left + tr.right) / 2, (r.bottom + tr.bottom) / 2)
        };
        let hdc = GetDC(null_mut());
        if hdc.is_null() {
            return None;
        }
        let c = GetPixel(hdc, x, y);
        ReleaseDC(null_mut(), hdc);
        if c != 0xFFFF_FFFF {
            Some(c)
        } else {
            None
        }
    }
}

fn taskbar_look() -> TaskbarLook {
    let sampled = sample_taskbar_color();
    let bg = sampled.unwrap_or_else(|| {
        if reg_dword("SystemUsesLightTheme") == Some(1) {
            rgb(243, 243, 243)
        } else {
            rgb(30, 31, 35)
        }
    });
    let dark = luma(bg) < 140;
    TaskbarLook {
        bg,
        dark,
        fg: if dark { rgb(255, 255, 255) } else { rgb(28, 30, 36) },
        green: if dark { rgb(94, 211, 138) } else { rgb(22, 163, 74) },
        muted: if dark { rgb(142, 146, 156) } else { rgb(108, 116, 130) },
        amber: if dark { rgb(251, 191, 36) } else { rgb(217, 119, 6) },
    }
}

fn fill_fixed(dst: &mut [u16], s: &str) {
    for x in dst.iter_mut() {
        *x = 0;
    }
    for (i, ch) in s.encode_utf16().take(dst.len().saturating_sub(1)).enumerate() {
        dst[i] = ch;
    }
}

fn truncate_chars(s: &str, max: usize) -> String {
    if s.chars().count() <= max {
        s.to_string()
    } else {
        let mut out: String = s.chars().take(max.saturating_sub(1)).collect();
        out.push('…');
        out
    }
}

fn create_font(height: i32, weight: i32) -> HFONT {
    let face = wide("Segoe UI");
    unsafe {
        CreateFontW(
            -height.max(8),
            0,
            0,
            0,
            weight,
            0,
            0,
            0,
            DEFAULT_CHARSET as u32,
            OUT_DEFAULT_PRECIS as u32,
            CLIP_DEFAULT_PRECIS as u32,
            CLEARTYPE_QUALITY as u32,
            (DEFAULT_PITCH | FF_DONTCARE) as u32,
            face.as_ptr(),
        )
    }
}

unsafe fn gdi_text(hdc: HDC, s: &str, size: i32, weight: i32, color: COLORREF, rc: RECT, flags: u32) {
    let font = create_font(px(size), weight);
    let of = SelectObject(hdc, font as HGDIOBJ);
    SetBkMode(hdc, TRANSPARENT as i32);
    SetTextColor(hdc, color);
    let mut w: Vec<u16> = s.encode_utf16().collect();
    let mut r = rc;
    let _ = DrawTextW(hdc, w.as_mut_ptr(), w.len() as i32, &mut r, flags | DT_NOPREFIX);
    SelectObject(hdc, of);
    let _ = DeleteObject(font as HGDIOBJ);
}

unsafe fn fill_round_rect(hdc: HDC, rc: RECT, radius: i32, fill: COLORREF, border: COLORREF, bw: i32) {
    let brush = CreateSolidBrush(fill);
    let pen = CreatePen(PS_SOLID, bw.max(1), border);
    let op = SelectObject(hdc, pen as HGDIOBJ);
    let ob = SelectObject(hdc, brush as HGDIOBJ);
    let _ = RoundRect(hdc, rc.left, rc.top, rc.right, rc.bottom, radius * 2, radius * 2);
    SelectObject(hdc, op);
    SelectObject(hdc, ob);
    let _ = DeleteObject(pen as HGDIOBJ);
    let _ = DeleteObject(brush as HGDIOBJ);
}

fn lrect(x: i32, y: i32, w: i32, h: i32) -> RECT {
    RECT {
        left: px(x),
        top: px(y),
        right: px(x + w),
        bottom: px(y + h),
    }
}

// ---------------------------------------------------------------------------
// App helpers
// ---------------------------------------------------------------------------

fn status_text(st: &mail::Status) -> String {
    match st.kind {
        STATUS_OK => {
            let mut s = format!("IMAP работает, папок: {}", st.folders);
            if !st.folder_errors.is_empty() {
                s.push_str(&format!(", ошибок: {}", st.folder_errors.len()));
            }
            s
        }
        STATUS_ERROR => format!("Ошибка: {}", truncate_chars(st.error.as_deref().unwrap_or("неизвестно"), 120)),
        _ => "Подключение…".into(),
    }
}

fn tray_tip() -> String {
    let app = core();
    let rt = app.runtime.lock().unwrap();
    let st = app.status.lock().unwrap().clone();
    let mut lines: Vec<String> = Vec::new();
    if rt.unread > 0 {
        lines.push(format!("MailDock — новых писем: {}", rt.unread));
    } else {
        lines.push("MailDock — новых писем нет".into());
    }
    lines.push(status_text(&st));
    if let Some(m) = rt.recent.first() {
        lines.push(format!(
            "{}: {} [{}]",
            truncate_chars(&m.from, 28),
            truncate_chars(&m.subject, 48),
            truncate_chars(&m.folder, 20)
        ));
    }
    let joined = lines.join("\n");
    let mut parts: Vec<String> = Vec::new();
    let mut used = 0usize;
    for line in joined.lines() {
        let l = truncate_chars(line, 120usize.saturating_sub(used));
        used += l.chars().count() + 1;
        parts.push(l);
        if used >= 118 {
            break;
        }
    }
    parts.join("\n")
}

fn cfg_open_url() -> String {
    core().cfg.lock().unwrap().open_url.trim().to_string()
}

fn resolve_click_action(cfg: &Config) -> &'static str {
    match cfg.click_action.as_str() {
        "site" => "site",
        "settings" => "settings",
        "none" => "none",
        _ => {
            if cfg.open_url.trim().is_empty() {
                "settings"
            } else {
                "site"
            }
        }
    }
}

fn effective_click_action() -> &'static str {
    resolve_click_action(&core().cfg.lock().unwrap())
}

fn click_action_index(mode: &str, url: &str) -> usize {
    match mode {
        "site" => 0,
        "settings" => 1,
        "none" => 2,
        _ => {
            if url.trim().is_empty() {
                1
            } else {
                0
            }
        }
    }
}

fn open_url(url: &str) {
    if url.is_empty() {
        return;
    }
    let w = wide(url);
    unsafe {
        ShellExecuteW(null_mut(), wide("open").as_ptr(), w.as_ptr(), null(), null(), SW_SHOWNORMAL);
    }
}

fn apply_autostart(enable: bool) {
    let exe = std::env::current_exe().map(|p| p.to_string_lossy().to_string()).unwrap_or_default();
    let key = r"HKCU\Software\Microsoft\Windows\CurrentVersion\Run";
    let mut cmd = std::process::Command::new("reg");
    if enable {
        cmd.args(["add", key, "/v", "MailDock", "/t", "REG_SZ", "/d", &format!("\"{exe}\""), "/f"]);
    } else {
        cmd.args(["delete", key, "/v", "MailDock", "/f"]);
    }
    let _ = cmd.creation_flags(0x08000000).output();
}

// ---------------------------------------------------------------------------
// Anchors / geometry
// ---------------------------------------------------------------------------

fn is_taskbar_anchor(anchor: &str) -> bool {
    anchor.starts_with("task")
}

fn taskbar_left_side(anchor: &str) -> bool {
    !matches!(anchor, "task-r" | "task-tr" | "task-br")
}

fn normalize_anchor(anchor: &str) -> &'static str {
    if let Some((key, _)) = ANCHORS.iter().find(|(k, _)| *k == anchor) {
        return key;
    }
    if is_taskbar_anchor(anchor) {
        if taskbar_left_side(anchor) {
            "task-l"
        } else {
            "task-r"
        }
    } else {
        match anchor {
            "work-tl" | "work-tr" | "work-bl" => ANCHORS.iter().find(|(k, _)| *k == anchor).map(|(k, _)| *k).unwrap_or("work-br"),
            _ => "work-br",
        }
    }
}

fn widget_size(anchor: &str) -> (i32, i32) {
    if is_taskbar_anchor(anchor) {
        (px(58), px(30))
    } else {
        (px(92), px(38))
    }
}

fn work_area() -> RECT {
    let mut r: RECT = unsafe { zeroed() };
    unsafe {
        SystemParametersInfoW(SPI_GETWORKAREA, 0, &mut r as *mut _ as *mut c_void, 0);
    }
    r
}

fn tray_window() -> HWND {
    unsafe { FindWindowW(wide("Shell_TrayWnd").as_ptr(), null()) }
}

fn taskbar_rect() -> Option<RECT> {
    unsafe {
        let h = tray_window();
        if h.is_null() {
            return None;
        }
        let mut r: RECT = zeroed();
        if GetWindowRect(h, &mut r) == 0 || r.right <= r.left || r.bottom <= r.top {
            return None;
        }
        Some(r)
    }
}

fn tray_notify_rect() -> Option<RECT> {
    unsafe {
        let tray = tray_window();
        if tray.is_null() {
            return None;
        }
        let h = FindWindowExW(tray, null_mut(), wide("TrayNotifyWnd").as_ptr(), null());
        if h.is_null() || IsWindowVisible(h) == 0 {
            return None;
        }
        let mut r: RECT = zeroed();
        if GetWindowRect(h, &mut r) == 0 || r.right <= r.left {
            return None;
        }
        Some(r)
    }
}

fn anchor_pos(anchor: &str) -> (i32, i32) {
    let anchor = normalize_anchor(anchor);
    let (ww, wh) = widget_size(anchor);
    let sw = unsafe { GetSystemMetrics(SM_CXSCREEN) };
    let sh = unsafe { GetSystemMetrics(SM_CYSCREEN) };
    let (x, y) = if is_taskbar_anchor(anchor) {
        let bar = taskbar_rect().unwrap_or_else(work_area);
        let horizontal = (bar.right - bar.left) >= (bar.bottom - bar.top);
        let left_side = taskbar_left_side(anchor);
        if horizontal {
            let x = if left_side {
                bar.left + px(3)
            } else {
                tray_notify_rect()
                    .map(|r| r.left - px(4) - ww)
                    .unwrap_or(bar.right - px(6) - ww)
            };
            let y = bar.top + ((bar.bottom - bar.top) - wh) / 2;
            (x, y)
        } else {
            let y = if left_side {
                bar.top + px(3)
            } else {
                bar.bottom - px(6) - wh
            };
            let x = bar.left + ((bar.right - bar.left) - ww) / 2;
            (x, y)
        }
    } else {
        let base = work_area();
        let m = px(10);
        let left = anchor.ends_with('l');
        let top = anchor.starts_with("work-t");
        let x = if left { base.left + m } else { base.right - m - ww };
        let y = if top { base.top + m } else { base.bottom - m - wh };
        (x, y)
    };
    (x.clamp(0, (sw - ww).max(0)), y.clamp(0, (sh - wh).max(0)))
}

fn nearest_anchor(x: i32, y: i32) -> &'static str {
    let mut best = ANCHORS[0].0;
    let mut best_d = i64::MAX;
    for (key, _) in ANCHORS {
        let (ax, ay) = anchor_pos(key);
        let d = (ax as i64 - x as i64).pow(2) + (ay as i64 - y as i64).pow(2);
        if d < best_d {
            best_d = d;
            best = key;
        }
    }
    best
}

fn apply_widget_shape(hwnd: HWND, anchor: &str, ww: i32, wh: i32) {
    unsafe {
        if is_taskbar_anchor(anchor) {
            SetWindowRgn(hwnd, null_mut(), 1);
        } else {
            let rgn = CreateRoundRectRgn(0, 0, ww + 1, wh + 1, px(20), px(20));
            SetWindowRgn(hwnd, rgn, 1);
        }
    }
}

fn position_widget(hwnd: HWND, anchor: &str) {
    let anchor = normalize_anchor(anchor);
    let (x, y) = anchor_pos(anchor);
    let (ww, wh) = widget_size(anchor);
    apply_widget_shape(hwnd, anchor, ww, wh);
    unsafe {
        SetWindowPos(hwnd, HWND_TOPMOST, x, y, ww, wh, SWP_NOACTIVATE | SWP_SHOWWINDOW);
    }
}

// ---------------------------------------------------------------------------
// Tray / icons
// ---------------------------------------------------------------------------

fn in_rrect(x: f32, y: f32, x1: f32, y1: f32, x2: f32, y2: f32, r: f32) -> bool {
    if x < x1 || x > x2 || y < y1 || y > y2 {
        return false;
    }
    let cx = x.clamp(x1 + r, x2 - r);
    let cy = y.clamp(y1 + r, y2 - r);
    (x - cx) * (x - cx) + (y - cy) * (y - cy) <= r * r
}

fn dist_seg(px: f32, py: f32, ax: f32, ay: f32, bx: f32, by: f32) -> f32 {
    let vx = bx - ax;
    let vy = by - ay;
    let wx = px - ax;
    let wy = py - ay;
    let t = ((wx * vx + wy * vy) / (vx * vx + vy * vy)).clamp(0.0, 1.0);
    let dx = px - (ax + t * vx);
    let dy = py - (ay + t * vy);
    (dx * dx + dy * dy).sqrt()
}

fn icon_pixel(fx: f32, fy: f32, fg: (u8, u8, u8), dot: Option<(u8, u8, u8)>) -> Option<(u8, u8, u8)> {
    if let Some(c) = dot {
        let d2 = (fx - 25.0) * (fx - 25.0) + (fy - 6.5) * (fy - 6.5);
        if d2 <= 6.0 * 6.0 {
            return Some(c);
        }
        if d2 <= 7.8 * 7.8 {
            return None;
        }
    }
    let outer = in_rrect(fx, fy, 4.5, 8.5, 27.5, 23.5, 3.2);
    let inner = in_rrect(fx, fy, 6.7, 10.7, 25.3, 21.3, 1.6);
    let ring = outer && !inner;
    let flap = dist_seg(fx, fy, 7.2, 11.2, 16.0, 17.2) <= 1.05
        || dist_seg(fx, fy, 16.0, 17.2, 24.8, 11.2) <= 1.05;
    if ring || flap {
        Some(fg)
    } else {
        None
    }
}

fn make_tray_icon(unread: bool, error: bool) -> HICON {
    let look = taskbar_look();
    let fg = if look.dark { (255u8, 255u8, 255u8) } else { (28u8, 30u8, 36u8) };
    let dot = if unread {
        Some(if look.dark { (74u8, 222u8, 128u8) } else { (22u8, 163u8, 74u8) })
    } else if error {
        Some((245u8, 158u8, 11u8))
    } else {
        None
    };
    let size = 32i32;
    let mut pixels = vec![0u8; (size * size * 4) as usize];
    for y in 0..size {
        for x in 0..size {
            let mut acc = [0f32; 4];
            let mut cov = 0f32;
            for sy in 0..2 {
                for sx in 0..2 {
                    let fx = x as f32 + (sx as f32 + 0.5) / 2.0;
                    let fy = y as f32 + (sy as f32 + 0.5) / 2.0;
                    if let Some((r, g, b)) = icon_pixel(fx, fy, fg, dot) {
                        acc[0] += r as f32;
                        acc[1] += g as f32;
                        acc[2] += b as f32;
                        cov += 1.0;
                    }
                }
            }
            let idx = ((y * size + x) * 4) as usize;
            if cov > 0.0 {
                pixels[idx] = (acc[2] / cov).round() as u8;
                pixels[idx + 1] = (acc[1] / cov).round() as u8;
                pixels[idx + 2] = (acc[0] / cov).round() as u8;
                pixels[idx + 3] = ((cov / 4.0) * 255.0).round() as u8;
            }
        }
    }
    unsafe {
        let mut bi: BITMAPINFO = zeroed();
        bi.bmiHeader.biSize = size_of::<BITMAPINFOHEADER>() as u32;
        bi.bmiHeader.biWidth = size;
        bi.bmiHeader.biHeight = -size;
        bi.bmiHeader.biPlanes = 1;
        bi.bmiHeader.biBitCount = 32;
        bi.bmiHeader.biCompression = BI_RGB;
        let mut bits: *mut c_void = null_mut();
        let dc = GetDC(null_mut());
        let color = CreateDIBSection(dc, &bi, DIB_RGB_COLORS, &mut bits, null_mut(), 0);
        ReleaseDC(null_mut(), dc);
        if color.is_null() {
            return null_mut();
        }
        std::ptr::copy_nonoverlapping(pixels.as_ptr(), bits as *mut u8, pixels.len());
        let mut mask_bits = vec![0u8; ((size * size) / 8) as usize];
        for y in 0..size {
            for x in 0..size {
                let a = pixels[((y * size + x) * 4 + 3) as usize];
                if a == 0 {
                    let bit = (y * size + x) as usize;
                    mask_bits[bit / 8] |= 1 << (7 - (bit % 8));
                }
            }
        }
        let mask = CreateBitmap(size, size, 1, 1, mask_bits.as_ptr() as *const c_void);
        let info = ICONINFO {
            fIcon: 1,
            xHotspot: 0,
            yHotspot: 0,
            hbmMask: mask,
            hbmColor: color,
        };
        let icon = CreateIconIndirect(&info);
        let _ = DeleteObject(color as HGDIOBJ);
        let _ = DeleteObject(mask as HGDIOBJ);
        icon
    }
}

fn tray_add(hwnd: HWND, icon: HICON, tip: &str) {
    unsafe {
        let mut nid: NOTIFYICONDATAW = zeroed();
        nid.cbSize = size_of::<NOTIFYICONDATAW>() as u32;
        nid.hWnd = hwnd;
        nid.uID = TRAY_ID;
        nid.uFlags = NIF_MESSAGE | NIF_ICON | NIF_TIP | NIF_SHOWTIP;
        nid.uCallbackMessage = WM_TRAY;
        nid.hIcon = icon;
        fill_fixed(&mut nid.szTip, tip);
        Shell_NotifyIconW(NIM_ADD, &nid);
    }
}

fn tray_modify(hwnd: HWND, icon: HICON, tip: &str) {
    unsafe {
        let mut nid: NOTIFYICONDATAW = zeroed();
        nid.cbSize = size_of::<NOTIFYICONDATAW>() as u32;
        nid.hWnd = hwnd;
        nid.uID = TRAY_ID;
        nid.uFlags = NIF_ICON | NIF_TIP;
        nid.hIcon = icon;
        fill_fixed(&mut nid.szTip, tip);
        Shell_NotifyIconW(NIM_MODIFY, &nid);
    }
}

fn tray_remove(hwnd: HWND) {
    unsafe {
        let mut nid: NOTIFYICONDATAW = zeroed();
        nid.cbSize = size_of::<NOTIFYICONDATAW>() as u32;
        nid.hWnd = hwnd;
        nid.uID = TRAY_ID;
        Shell_NotifyIconW(NIM_DELETE, &nid);
    }
}

fn tray_balloon(hwnd: HWND, title: &str, text: &str, flags: NOTIFY_ICON_INFOTIP_FLAGS) {
    unsafe {
        let mut nid: NOTIFYICONDATAW = zeroed();
        nid.cbSize = size_of::<NOTIFYICONDATAW>() as u32;
        nid.hWnd = hwnd;
        nid.uID = TRAY_ID;
        nid.uFlags = NIF_INFO;
        fill_fixed(&mut nid.szInfoTitle, title);
        fill_fixed(&mut nid.szInfo, text);
        nid.dwInfoFlags = flags;
        nid.Anonymous.uTimeout = 10000;
        Shell_NotifyIconW(NIM_MODIFY, &nid);
    }
}

fn refresh_tray() {
    let app = core();
    let (unread, kind) = {
        let rt = app.runtime.lock().unwrap();
        let st = app.status.lock().unwrap();
        (rt.unread, st.kind)
    };
    let icon = make_tray_icon(unread > 0, kind == STATUS_ERROR);
    if icon.is_null() {
        return;
    }
    let old = TRAY_HICON.swap(icon as isize, Ordering::SeqCst);
    let hwnd = ctrl_hwnd();
    if !hwnd.is_null() {
        tray_modify(hwnd, icon, &tray_tip());
    }
    if old != 0 {
        unsafe {
            let _ = DestroyIcon(hwnd_from(old) as HICON);
        }
    }
}

// ---------------------------------------------------------------------------
// Widget painting
// ---------------------------------------------------------------------------

fn paint_widget(hwnd: HWND) {
    let app = core();
    let (unread, kind) = {
        let rt = app.runtime.lock().unwrap();
        let st = app.status.lock().unwrap();
        (rt.unread, st.kind)
    };
    let anchor = normalize_anchor(&app.cfg.lock().unwrap().anchor);
    let taskbar = is_taskbar_anchor(anchor);
    let th = theme();
    let look = taskbar_look();
    unsafe {
        let mut ps: PAINTSTRUCT = zeroed();
        let hdc = BeginPaint(hwnd, &mut ps);
        let mut rc: RECT = zeroed();
        GetClientRect(hwnd, &mut rc);
        let (w, h) = (rc.right, rc.bottom);
        let mem = CreateCompatibleDC(hdc);
        let bmp = CreateCompatibleBitmap(hdc, w, h);
        let old_bmp = SelectObject(mem, bmp as HGDIOBJ);

        let (bg, fg, green, muted, amber) = if taskbar {
            (look.bg, look.fg, look.green, look.muted, look.amber)
        } else {
            (th.card, th.text, th.green, th.muted, th.amber)
        };

        if taskbar {
            let brush = CreateSolidBrush(bg);
            FillRect(mem, &rc, brush);
            let _ = DeleteObject(brush as HGDIOBJ);
        } else {
            fill_round_rect(mem, RECT { left: 0, top: 0, right: w, bottom: h }, px(19), bg, th.border, 1);
        }

        // Envelope icon.
        let (ix, iw, ih, text_size) = if taskbar {
            (px(5), px(17), px(12), 15)
        } else {
            (px(14), px(22), px(15), 17)
        };
        let iy = (h - ih) / 2;
        let icon_color = if kind == STATUS_ERROR && unread == 0 { amber } else { fg };
        let pen = CreatePen(PS_SOLID, if taskbar { px(1).max(1) } else { px(2).max(1) }, icon_color);
        let old_pen = SelectObject(mem, pen as HGDIOBJ);
        let old_brush = SelectObject(mem, GetStockObject(HOLLOW_BRUSH));
        let _ = RoundRect(mem, ix, iy, ix + iw, iy + ih, px(4), px(4));
        let _ = MoveToEx(mem, ix + px(1), iy + px(2), null_mut());
        let _ = LineTo(mem, ix + iw / 2, iy + (ih * 2) / 3);
        let _ = LineTo(mem, ix + iw - px(1), iy + px(2));
        let _ = SelectObject(mem, old_pen);
        let _ = SelectObject(mem, old_brush);
        let _ = DeleteObject(pen as HGDIOBJ);

        // Count / status.
        let (text, color) = if unread > 0 {
            (if unread > 99 { "99+".to_string() } else { unread.to_string() }, green)
        } else if kind == STATUS_ERROR {
            ("!".to_string(), amber)
        } else if kind == STATUS_CONNECTING {
            ("…".to_string(), muted)
        } else {
            ("0".to_string(), green)
        };
        let font = create_font(px(text_size), FW_SEMIBOLD as i32);
        let old_font = SelectObject(mem, font as HGDIOBJ);
        SetBkMode(mem, TRANSPARENT as i32);
        SetTextColor(mem, color);
        let tw: Vec<u16> = text.encode_utf16().collect();
        let mut trc = RECT {
            left: ix + iw + px(if taskbar { 4 } else { 5 }),
            top: 0,
            right: w - px(if taskbar { 4 } else { 8 }),
            bottom: h,
        };
        let _ = DrawTextW(
            mem,
            tw.as_ptr(),
            tw.len() as i32,
            &mut trc,
            DT_CENTER | DT_VCENTER | DT_SINGLELINE | DT_NOPREFIX,
        );
        let _ = SelectObject(mem, old_font);
        let _ = DeleteObject(font as HGDIOBJ);

        let _ = BitBlt(hdc, 0, 0, w, h, mem, 0, 0, SRCCOPY);
        let _ = SelectObject(mem, old_bmp);
        let _ = DeleteObject(bmp as HGDIOBJ);
        let _ = DeleteDC(mem);
        let _ = EndPaint(hwnd, &ps);
    }
}

fn invalidate_widget() {
    let h = widget_hwnd();
    if !h.is_null() {
        unsafe {
            let _ = InvalidateRect(h, null(), 0);
        }
    }
}

// ---------------------------------------------------------------------------
// Widget window
// ---------------------------------------------------------------------------

fn set_widget_visible(show: bool) {
    let h = widget_hwnd();
    if h.is_null() {
        if show {
            create_widget();
        }
        return;
    }
    unsafe {
        if show {
            if HIDDEN_FS.with(|c| c.get()) {
                return;
            }
            let anchor = normalize_anchor(&core().cfg.lock().unwrap().anchor);
            position_widget(h, anchor);
            ShowWindow(h, SW_SHOWNOACTIVATE);
            invalidate_widget();
        } else {
            ShowWindow(h, SW_HIDE);
        }
    }
}

fn create_widget() {
    if !widget_hwnd().is_null() {
        return;
    }
    unsafe {
        let hinst = GetModuleHandleW(null());
        let arrow = LoadCursorW(null_mut(), IDC_ARROW);
        let cls = wide(CLASS_WIDGET);
        let title = wide("MailDock");
        let anchor = normalize_anchor(&core().cfg.lock().unwrap().anchor);
        let (x, y) = anchor_pos(anchor);
        let (w, h) = widget_size(anchor);
        let hwnd = CreateWindowExW(
            WS_EX_TOPMOST | WS_EX_TOOLWINDOW,
            cls.as_ptr(),
            title.as_ptr(),
            WS_POPUP,
            x,
            y,
            w,
            h,
            null_mut(),
            null_mut(),
            hinst,
            null(),
        );
        if hwnd.is_null() {
            return;
        }
        WIDGET.store(hwnd as isize, Ordering::SeqCst);
        let _ = arrow;
        position_widget(hwnd, anchor);
        ShowWindow(hwnd, SW_SHOWNOACTIVATE);
    }
}

fn save_anchor(anchor: &str) {
    let app = core();
    let mut cfg = app.cfg.lock().unwrap();
    if cfg.anchor == anchor {
        return;
    }
    cfg.anchor = anchor.to_string();
    let snapshot = cfg.clone();
    drop(cfg);
    let _ = save_config(&app.cfg_path, &snapshot);
}

fn click_throttled() -> bool {
    LAST_CLICK.with(|c| {
        let now = Instant::now();
        let mut c = c.borrow_mut();
        if let Some(t) = *c {
            let limit = unsafe { GetDoubleClickTime() } as u64;
            if now.duration_since(t) < Duration::from_millis(limit.max(200)) {
                return true;
            }
        }
        *c = Some(now);
        false
    })
}

fn perform_click_action() {
    let action = effective_click_action();
    match action {
        "site" => {
            let app = core();
            let url = cfg_open_url();
            if !url.is_empty() {
                app.runtime.lock().unwrap().unread = 0;
                open_url(&url);
                refresh_all();
            }
        }
        "settings" => open_settings(),
        _ => {}
    }
}

fn toggle_widget() {
    let app = core();
    let show = {
        let mut cfg = app.cfg.lock().unwrap();
        cfg.show_widget = !cfg.show_widget;
        let snapshot = cfg.clone();
        let v = cfg.show_widget;
        drop(cfg);
        let _ = save_config(&app.cfg_path, &snapshot);
        v
    };
    set_widget_visible(show);
    refresh_tray();
}

fn toggle_autostart() {
    let app = core();
    let enable = {
        let mut cfg = app.cfg.lock().unwrap();
        cfg.autostart = !cfg.autostart;
        let snapshot = cfg.clone();
        let v = cfg.autostart;
        drop(cfg);
        let _ = save_config(&app.cfg_path, &snapshot);
        v
    };
    apply_autostart(enable);
}

impl PopupMenu {
    fn new() -> Self {
        Self { menu: unsafe { CreatePopupMenu() }, entries: Vec::new() }
    }

    fn item(&mut self, id: usize, text: &str, checked: bool, disabled: bool) {
        if self.menu.is_null() {
            return;
        }
        let e = Box::new(MenuEntry { text: text.to_string(), checked, separator: false });
        let ptr = (&*e as *const MenuEntry) as usize as *const u16;
        let flags = MF_OWNERDRAW | if disabled { MF_DISABLED | MF_GRAYED } else { 0 };
        unsafe {
            AppendMenuW(self.menu, flags, id, ptr);
        }
        self.entries.push(e);
    }

    fn separator(&mut self) {
        if self.menu.is_null() {
            return;
        }
        let e = Box::new(MenuEntry { text: String::new(), checked: false, separator: true });
        let ptr = (&*e as *const MenuEntry) as usize as *const u16;
        unsafe {
            AppendMenuW(self.menu, MF_OWNERDRAW | MF_DISABLED | MF_GRAYED, 0, ptr);
        }
        self.entries.push(e);
    }
}

impl Drop for PopupMenu {
    fn drop(&mut self) {
        if !self.menu.is_null() {
            unsafe {
                let _ = DestroyMenu(self.menu);
            }
        }
    }
}

fn menu_brush(th: &Theme) -> isize {
    let cell = if th.dark { &BRUSH_MENU_DARK } else { &BRUSH_MENU_LIGHT };
    *cell.get_or_init(|| unsafe { CreateSolidBrush(th.card) as isize })
}

fn bg_brush(th: &Theme) -> isize {
    let cell = if th.dark { &BRUSH_BG_DARK } else { &BRUSH_BG_LIGHT };
    *cell.get_or_init(|| unsafe { CreateSolidBrush(th.bg) as isize })
}

fn menu_apply_style(m: &PopupMenu) {
    if m.menu.is_null() {
        return;
    }
    let th = theme();
    unsafe {
        let mut mi: MENUINFO = zeroed();
        mi.cbSize = size_of::<MENUINFO>() as u32;
        mi.fMask = MIM_BACKGROUND | MIM_STYLE;
        mi.dwStyle = MNS_NOCHECK;
        mi.hbrBack = menu_brush(&th) as HBRUSH;
        let _ = SetMenuInfo(m.menu, &mi);
    }
}

fn track_menu(m: &PopupMenu, owner: HWND, x: i32, y: i32, flags: u32) -> u32 {
    if m.menu.is_null() {
        return 0;
    }
    menu_apply_style(m);
    unsafe {
        let _ = SetForegroundWindow(owner);
        let cmd = TrackPopupMenuEx(m.menu, flags | TPM_RETURNCMD | TPM_NONOTIFY, x, y, owner, null()) as u32;
        let _ = PostMessageW(owner, WM_NULL, 0, 0);
        cmd
    }
}

fn menu_under(owner: HWND, r: RECT) -> (i32, i32) {
    let mut pt = POINT { x: r.left, y: r.bottom + px(2) };
    unsafe {
        let _ = ClientToScreen(owner, &mut pt);
    }
    (pt.x, pt.y)
}

unsafe fn menu_measure(lparam: LPARAM) -> LRESULT {
    if lparam == 0 {
        return 0;
    }
    let mis = &mut *(lparam as *mut MeasureItemStruct);
    let ptr = mis.item_data as *const MenuEntry;
    if ptr.is_null() {
        return 0;
    }
    let e = &*ptr;
    if e.separator {
        mis.item_width = px(12) as u32;
        mis.item_height = px(9) as u32;
        return 1;
    }
    let hdc = GetDC(null_mut());
    let font = create_font(px(13), FW_NORMAL as i32);
    let old = SelectObject(hdc, font as HGDIOBJ);
    let mut w: Vec<u16> = e.text.encode_utf16().collect();
    let mut rc = RECT { left: 0, top: 0, right: 0, bottom: 0 };
    DrawTextW(hdc, w.as_mut_ptr(), w.len() as i32, &mut rc, DT_CALCRECT | DT_SINGLELINE | DT_NOPREFIX);
    SelectObject(hdc, old);
    let _ = DeleteObject(font as HGDIOBJ);
    ReleaseDC(null_mut(), hdc);
    let text_w = rc.right - rc.left;
    mis.item_width = (px(46) + text_w).max(px(180)) as u32;
    mis.item_height = px(30) as u32;
    1
}

unsafe fn menu_draw_item(lparam: LPARAM) -> LRESULT {
    if lparam == 0 {
        return 0;
    }
    let dis = &*(lparam as *const DrawItemStruct);
    if dis.ctl_type != ODT_MENU {
        return 0;
    }
    let ptr = dis.item_data as *const MenuEntry;
    if ptr.is_null() {
        return 0;
    }
    let e = &*ptr;
    let th = theme();
    let rc = dis.rc_item;
    let bg = CreateSolidBrush(th.card);
    FillRect(dis.hdc, &rc, bg);
    let _ = DeleteObject(bg as HGDIOBJ);
    if e.separator {
        let pen = CreatePen(PS_SOLID, 1, th.border);
        let op = SelectObject(dis.hdc, pen as HGDIOBJ);
        let y = (rc.top + rc.bottom) / 2;
        let _ = MoveToEx(dis.hdc, rc.left + px(10), y, null_mut());
        let _ = LineTo(dis.hdc, rc.right - px(10), y);
        SelectObject(dis.hdc, op);
        let _ = DeleteObject(pen as HGDIOBJ);
        return 1;
    }
    let selected = dis.item_state & ODS_SELECTED != 0;
    let disabled = dis.item_state & (ODS_DISABLED | ODS_GRAYED) != 0;
    if selected && !disabled {
        let hr = RECT {
            left: rc.left + px(4),
            top: rc.top + px(2),
            right: rc.right - px(4),
            bottom: rc.bottom - px(2),
        };
        let fill = if th.dark { rgb(38, 43, 56) } else { rgb(235, 240, 250) };
        fill_round_rect(dis.hdc, hr, px(8), fill, fill, 1);
    }
    if e.checked {
        let pen = CreatePen(PS_SOLID, px(2).max(2), if disabled { th.muted } else { th.accent });
        let op = SelectObject(dis.hdc, pen as HGDIOBJ);
        let x = rc.left + px(12);
        let cy = (rc.top + rc.bottom) / 2;
        let _ = MoveToEx(dis.hdc, x, cy, null_mut());
        let _ = LineTo(dis.hdc, x + px(4), cy + px(5));
        let _ = LineTo(dis.hdc, x + px(12), cy - px(5));
        SelectObject(dis.hdc, op);
        let _ = DeleteObject(pen as HGDIOBJ);
    }
    gdi_text(
        dis.hdc,
        &e.text,
        13,
        FW_NORMAL as i32,
        if disabled { th.muted } else { th.text },
        RECT {
            left: rc.left + px(34),
            top: rc.top,
            right: rc.right - px(12),
            bottom: rc.bottom,
        },
        DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
    );
    1
}

fn show_menu(owner: HWND, x: i32, y: i32) {
    let app = core();
    let cfg = app.cfg.lock().unwrap().clone();
    let mut m = PopupMenu::new();
    m.item(ID_OPEN as usize, "Открыть почту", false, cfg.open_url.trim().is_empty());
    m.item(ID_SETTINGS as usize, "Настройки…", false, false);
    m.item(ID_TOGGLE_WIDGET as usize, "Показывать виджет", cfg.show_widget, false);
    m.item(ID_CHECK_NOW as usize, "Проверить сейчас", false, cfg.imap_host.trim().is_empty());
    m.separator();
    m.item(ID_AUTOSTART as usize, "Запускать при входе в Windows", cfg.autostart, false);
    m.separator();
    m.item(ID_EXIT as usize, "Выход", false, false);
    let cmd = track_menu(&m, owner, x, y, TPM_RIGHTBUTTON);
    match cmd {
        ID_OPEN => perform_click_action(),
        ID_SETTINGS => open_settings(),
        ID_TOGGLE_WIDGET => toggle_widget(),
        ID_CHECK_NOW => restart_worker(app),
        ID_AUTOSTART => toggle_autostart(),
        ID_EXIT => {
            let _ = unsafe { DestroyWindow(ctrl_hwnd()) };
        }
        _ => {}
    }
}

fn show_theme_menu(owner: HWND, r: RECT, current: u8) -> Option<u8> {
    let labels = ["Как в системе", "Светлая", "Тёмная"];
    let mut m = PopupMenu::new();
    for (i, label) in labels.iter().enumerate() {
        m.item(i + 1, label, (i as u8) == current, false);
    }
    let (x, y) = menu_under(owner, r);
    let cmd = track_menu(&m, owner, x, y, TPM_LEFTALIGN | TPM_TOPALIGN);
    if (1..=3).contains(&cmd) {
        Some((cmd - 1) as u8)
    } else {
        None
    }
}

fn pick_anchor(owner: HWND, r: RECT, current: usize) -> Option<usize> {
    let mut m = PopupMenu::new();
    for (i, (_, text)) in ANCHORS.iter().enumerate() {
        m.item(i + 1, text, i == current, false);
    }
    let (x, y) = menu_under(owner, r);
    let cmd = track_menu(&m, owner, x, y, TPM_LEFTALIGN | TPM_TOPALIGN);
    if cmd >= 1 && (cmd as usize) <= ANCHORS.len() {
        Some((cmd - 1) as usize)
    } else {
        None
    }
}

fn pick_click_action(owner: HWND, r: RECT, current: usize) -> Option<usize> {
    let mut m = PopupMenu::new();
    for (i, (_, text)) in CLICK_ACTIONS.iter().enumerate() {
        m.item(i + 1, text, i == current, false);
    }
    let (x, y) = menu_under(owner, r);
    let cmd = track_menu(&m, owner, x, y, TPM_LEFTALIGN | TPM_TOPALIGN);
    if cmd >= 1 && (cmd as usize) <= CLICK_ACTIONS.len() {
        Some((cmd - 1) as usize)
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Notifications and refresh
// ---------------------------------------------------------------------------

fn refresh_all() {
    invalidate_widget();
    refresh_tray();
    update_settings_status();
}

fn process_notify_queue() {
    let item = NOTIFY_QUEUE.with(|q| q.borrow_mut().pop_front());
    let Some(m) = item else {
        return;
    };
    let title = format!("Новое письмо — {}", truncate_chars(&m.folder, 40));
    let text = format!("{}: {}", truncate_chars(&m.from, 60), truncate_chars(&m.subject, 160));
    let ctrl = ctrl_hwnd();
    if !ctrl.is_null() {
        tray_balloon(ctrl, &title, &text, NIIF_INFO);
    }
}

fn on_mail() {
    let app = core();
    {
        let mut rt = app.runtime.lock().unwrap();
        let drained: Vec<MailItem> = rt.pending_notify.drain(..).collect();
        NOTIFY_QUEUE.with(|q| {
            let mut q = q.borrow_mut();
            for m in drained {
                q.push_back(m);
            }
        });
    }
    refresh_all();
    process_notify_queue();
}

fn on_status() {
    let app = core();
    let st = app.status.lock().unwrap().clone();
    if st.kind == STATUS_OK {
        LAST_ERROR_SHOWN.with(|e| *e.borrow_mut() = None);
    } else if st.kind == STATUS_ERROR {
        let err = st.error.clone().unwrap_or_default();
        let show_now = LAST_ERROR_SHOWN.with(|e| {
            let mut e = e.borrow_mut();
            if e.as_deref() == Some(err.as_str()) {
                false
            } else {
                *e = Some(err.clone());
                true
            }
        });
        if show_now && !err.is_empty() {
            let ctrl = ctrl_hwnd();
            if !ctrl.is_null() {
                tray_balloon(ctrl, "MailDock — ошибка IMAP", &truncate_chars(&err, 200), NIIF_WARNING);
            }
        }
    }
    refresh_all();
}

fn theme_mode_index(mode: &str) -> u8 {
    match mode {
        "light" => 1,
        "dark" => 2,
        _ => 0,
    }
}

fn resolve_dark(mode_idx: u8) -> bool {
    match mode_idx {
        1 => false,
        2 => true,
        _ => reg_dword("AppsUseLightTheme").map(|v| v == 0).unwrap_or(false),
    }
}

fn apply_dark(dark: bool) {
    *THEME.get_or_init(|| Mutex::new(theme_for(dark))).lock().unwrap() = theme_for(dark);
    invalidate_widget();
    refresh_tray();
    let s = settings_hwnd();
    if !s.is_null() && unsafe { IsWindow(s) } != 0 {
        unsafe {
            let darkv: i32 = if dark { 1 } else { 0 };
            let _ = DwmSetWindowAttribute(
                s,
                DWMWA_USE_IMMERSIVE_DARK_MODE as u32,
                &darkv as *const i32 as *const c_void,
                4,
            );
            let _ = RedrawWindow(
                s,
                null(),
                null_mut(),
                RDW_INVALIDATE | RDW_ERASE | RDW_ALLCHILDREN | RDW_UPDATENOW,
            );
        }
    }
}

fn refresh_theme() {
    let s = settings_hwnd();
    let mode_idx = if !s.is_null() && unsafe { IsWindow(s) } != 0 {
        SFORM.with(|f| f.borrow().theme_idx)
    } else {
        theme_mode_index(&core().cfg.lock().unwrap().theme)
    };
    apply_dark(resolve_dark(mode_idx));
}

fn theme_pill_rect() -> RECT {
    lrect(226, 18, 136, 32)
}

fn watchdog() {
    let app = core();
    let cfg = app.cfg.lock().unwrap().clone();
    let widget = widget_hwnd();
    if cfg.show_widget && !widget.is_null() {
        let dragging = DRAG.with(|d| d.borrow().down);
        if !dragging {
            // Hide the always-on-top widget while a fullscreen app is in the foreground.
            let mut fs = false;
            unsafe {
                let fg = GetForegroundWindow();
                if !fg.is_null() && fg != widget && fg != settings_hwnd() && fg != ctrl_hwnd() {
                    let mut r: RECT = zeroed();
                    if GetWindowRect(fg, &mut r) != 0 {
                        let sw = GetSystemMetrics(SM_CXSCREEN);
                        let sh = GetSystemMetrics(SM_CYSCREEN);
                        if r.left <= 0 && r.top <= 0 && r.right >= sw && r.bottom >= sh {
                            let mut cls = [0u16; 64];
                            let n = GetClassNameW(fg, cls.as_mut_ptr(), cls.len() as i32);
                            let name = String::from_utf16_lossy(&cls[..n.max(0) as usize]);
                            if name != "Progman" && name != "WorkerW" && name != "Shell_TrayWnd" {
                                fs = true;
                            }
                        }
                    }
                }
            }
            let was_hidden = HIDDEN_FS.with(|c| c.replace(fs));
            if fs && !was_hidden {
                unsafe {
                    ShowWindow(widget, SW_HIDE);
                }
                } else if !fs && was_hidden {
                position_widget(widget, &cfg.anchor);
                unsafe {
                    ShowWindow(widget, SW_SHOWNOACTIVATE);
                }
                invalidate_widget();
            }
            if !fs {
                let anchor = normalize_anchor(&cfg.anchor);
                let (ax, ay) = anchor_pos(anchor);
                let (ww, wh) = widget_size(anchor);
                let mut r: RECT = unsafe { zeroed() };
                unsafe {
                    GetWindowRect(widget, &mut r);
                    if r.left != ax || r.top != ay || r.right - r.left != ww || r.bottom - r.top != wh {
                        position_widget(widget, anchor);
                    } else {
                        SetWindowPos(
                            widget,
                            HWND_TOPMOST,
                            0,
                            0,
                            0,
                            0,
                            SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE,
                        );
                    }
                }
            }
        }
    }
    update_settings_status();
}

// ---------------------------------------------------------------------------
// Settings window
// ---------------------------------------------------------------------------

fn field_rects() -> [(usize, RECT); 6] {
    [
        (ID_HOST, lrect(42, 140, 360, 36)),
        (ID_PORT, lrect(418, 140, 180, 36)),
        (ID_USER, lrect(42, 198, 556, 36)),
        (ID_PASS, lrect(42, 256, 556, 36)),
        (ID_POLL, lrect(42, 576, 150, 36)),
        (ID_URL, lrect(42, 638, 556, 36)),
    ]
}

fn toggle_rects() -> [RECT; 2] {
    [lrect(360, 742, 38, 22), lrect(360, 784, 38, 22)]
}

fn toggle_hit_rects() -> [RECT; 2] {
    [lrect(360, 740, 238, 24), lrect(360, 782, 238, 24)]
}

fn anchor_rect() -> RECT {
    lrect(42, 764, 280, 36)
}

fn action_rect() -> RECT {
    lrect(208, 576, 390, 36)
}

fn folder_fetch_rect() -> RECT {
    lrect(454, 331, 144, 28)
}

fn folder_list_rect() -> RECT {
    lrect(42, 388, 556, 104)
}

fn folder_hint_rect() -> RECT {
    lrect(42, 362, 438, 20)
}

fn folder_page_text_rect() -> RECT {
    lrect(486, 362, 56, 20)
}

fn folder_pager_rects() -> [RECT; 2] {
    [lrect(548, 362, 22, 20), lrect(576, 362, 22, 20)]
}

fn settings_status_line(st: &mail::Status) -> String {
    match st.kind {
        STATUS_OK => {
            if st.folder_errors.is_empty() {
                format!("Статус: подключено, папок: {}.", st.folders)
            } else {
                format!("Статус: работает, ошибок по папкам: {}.", st.folder_errors.len())
            }
        }
        STATUS_ERROR => format!("Статус: {}", truncate_chars(st.error.as_deref().unwrap_or("ошибка"), 80)),
        _ => "Статус: подключение…".into(),
    }
}

fn update_settings_status() {
    let s = settings_hwnd();
    if s.is_null() || unsafe { IsWindow(s) } == 0 {
        return;
    }
    let line = {
        let st = core().status.lock().unwrap().clone();
        settings_status_line(&st)
    };
    let changed = LAST_STATUS_LINE.with(|c| {
        let mut c = c.borrow_mut();
        if *c == line {
            false
        } else {
            *c = line;
            true
        }
    });
    if changed {
        unsafe {
            let _ = RedrawWindow(s, null(), null_mut(), RDW_INVALIDATE | RDW_UPDATENOW);
        }
    }
}

unsafe fn get_text(h: HWND) -> String {
    if h.is_null() {
        return String::new();
    }
    let len = GetWindowTextLengthW(h);
    let mut buf = vec![0u16; (len + 1) as usize];
    let n = GetWindowTextW(h, buf.as_mut_ptr(), len + 1);
    String::from_utf16_lossy(&buf[..n.max(0) as usize])
}

fn field_brush(th: &Theme) -> isize {
    let cell = if th.dark { &BRUSH_FIELD_DARK } else { &BRUSH_FIELD_LIGHT };
    *cell.get_or_init(|| unsafe { CreateSolidBrush(th.field) as isize })
}

fn folder_pages(form: &SForm) -> usize {
    form.folders.len().div_ceil(10).max(1)
}

unsafe fn read_conn(hwnd: HWND) -> Result<(String, u16, String, String), String> {
    let host = get_text(GetDlgItem(hwnd, ID_HOST as i32)).trim().to_string();
    let port_s = get_text(GetDlgItem(hwnd, ID_PORT as i32)).trim().to_string();
    let user = get_text(GetDlgItem(hwnd, ID_USER as i32)).trim().to_string();
    let pass = get_text(GetDlgItem(hwnd, ID_PASS as i32));
    if host.is_empty() {
        return Err("Укажите IMAP-сервер.".into());
    }
    if user.is_empty() {
        return Err("Укажите логин.".into());
    }
    if pass.is_empty() {
        return Err("Укажите пароль (пароль приложения).".into());
    }
    let port = port_s
        .parse::<u16>()
        .ok()
        .filter(|p| *p > 0)
        .ok_or_else(|| "Порт должен быть числом от 1 до 65535.".to_string())?;
    Ok((host, port, user, pass))
}

fn folder_fetch_start(hwnd: HWND) {
    let (host, port, user, pass) = match unsafe { read_conn(hwnd) } {
        Ok(v) => v,
        Err(e) => {
            unsafe {
                MessageBoxW(hwnd, wide(&e).as_ptr(), wide("MailDock").as_ptr(), MB_OK | MB_ICONWARNING);
            }
            return;
        }
    };
    if SFORM.with(|f| f.borrow().folder_loading) {
        return;
    }
    SFORM.with(|f| {
        let mut f = f.borrow_mut();
        f.folder_loading = true;
        f.folder_error = None;
    });
    let gen = FOLDER_FETCH_GEN.fetch_add(1, Ordering::SeqCst) + 1;
    let btn = unsafe { GetDlgItem(hwnd, ID_FETCH as i32) };
    if !btn.is_null() {
        unsafe {
            EnableWindow(btn, 0);
        }
    }
    unsafe {
        let _ = InvalidateRect(hwnd, null(), 0);
    }
    let mut c = core().cfg.lock().unwrap().clone();
    c.imap_host = host;
    c.imap_port = port;
    c.imap_user = user;
    c.imap_password = pass;
    c.folders = None;
    let ctrl = core().ctrl_hwnd.load(Ordering::SeqCst);
    thread::spawn(move || {
        let res = fetch_folders(&c);
        *FOLDER_RESULT.get_or_init(|| Mutex::new(None)).lock().unwrap() = Some((gen, res));
        let h = hwnd_from(ctrl);
        if !h.is_null() {
            unsafe {
                PostMessageW(h, WM_APP_FOLDERS, 0, 0);
            }
        }
    });
}

fn on_folders_result() {
    let taken = FOLDER_RESULT.get_or_init(|| Mutex::new(None)).lock().unwrap().take();
    let Some((gen, res)) = taken else {
        return;
    };
    if gen != FOLDER_FETCH_GEN.load(Ordering::SeqCst) {
        return;
    }
    let s = settings_hwnd();
    if s.is_null() || unsafe { IsWindow(s) } == 0 {
        return;
    }
    let btn = unsafe { GetDlgItem(s, ID_FETCH as i32) };
    if !btn.is_null() {
        unsafe {
            EnableWindow(btn, 1);
        }
    }
    let cfg = core().cfg.lock().unwrap().clone();
    SFORM.with(|f| {
        let mut f = f.borrow_mut();
        f.folder_loading = false;
        match res {
            Ok(list) => {
                let old_folders = std::mem::take(&mut f.folders);
                let old_checked = std::mem::take(&mut f.checked);
                let mut checked = Vec::with_capacity(list.len());
                for e in &list {
                    let c = match old_folders.iter().position(|x| x.name == e.name) {
                        Some(i) if i < old_checked.len() => old_checked[i],
                        _ => match cfg.folders.as_ref().filter(|v| !v.is_empty()) {
                            Some(names) => names.iter().any(|n| n == &e.name),
                            None => !e.default_excluded,
                        },
                    };
                    checked.push(c);
                }
                f.folders = list;
                f.checked = checked;
                f.folders_loaded = true;
                f.folder_error = None;
                f.folder_page = 0;
            }
            Err(e) => f.folder_error = Some(e),
        }
    });
    unsafe {
        let _ = InvalidateRect(s, null(), 0);
    }
}

unsafe fn draw_toggle(hdc: HDC, th: &Theme, tr: RECT, on: bool, label: &str, lrc: RECT) {
    let fill = if on {
        th.accent
    } else if th.dark {
        rgb(55, 58, 66)
    } else {
        rgb(203, 208, 218)
    };
    fill_round_rect(hdc, tr, (tr.bottom - tr.top) / 2, fill, fill, 1);
    let d = tr.bottom - tr.top - px(4);
    let cx = if on { tr.right - px(2) - d / 2 } else { tr.left + px(2) + d / 2 };
    let cy = (tr.top + tr.bottom) / 2;
    let brush = CreateSolidBrush(rgb(255, 255, 255));
    let pen = CreatePen(PS_SOLID, 1, rgb(255, 255, 255));
    let op = SelectObject(hdc, pen as HGDIOBJ);
    let ob = SelectObject(hdc, brush as HGDIOBJ);
    let _ = Ellipse(hdc, cx - d / 2, cy - d / 2, cx + d / 2 + 1, cy + d / 2 + 1);
    SelectObject(hdc, op);
    SelectObject(hdc, ob);
    let _ = DeleteObject(pen as HGDIOBJ);
    let _ = DeleteObject(brush as HGDIOBJ);
    gdi_text(
        hdc,
        label,
        13,
        FW_NORMAL as i32,
        th.text,
        lrc,
        DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
    );
}

fn draw_envelope_glyph(hdc: HDC, rc: RECT, color: COLORREF, pen_w: i32) {
    unsafe {
        let pen = CreatePen(PS_SOLID, pen_w.max(1), color);
        let op = SelectObject(hdc, pen as HGDIOBJ);
        let ob = SelectObject(hdc, GetStockObject(HOLLOW_BRUSH));
        let w = rc.right - rc.left;
        let h = rc.bottom - rc.top;
        let _ = RoundRect(hdc, rc.left, rc.top, rc.right, rc.bottom, w / 4, w / 4);
        let _ = MoveToEx(hdc, rc.left + w / 12, rc.top + h / 5, null_mut());
        let _ = LineTo(hdc, rc.left + w / 2, rc.top + (h * 2) / 3);
        let _ = LineTo(hdc, rc.right - w / 12, rc.top + h / 5);
        SelectObject(hdc, op);
        SelectObject(hdc, ob);
        let _ = DeleteObject(pen as HGDIOBJ);
    }
}

unsafe fn draw_checkbox(hdc: HDC, th: &Theme, x: i32, y: i32, size: i32, checked: bool) {
    let r = RECT { left: x, top: y, right: x + size, bottom: y + size };
    if checked {
        fill_round_rect(hdc, r, px(4), th.accent, th.accent, 1);
        let pen = CreatePen(PS_SOLID, px(2).max(2), rgb(255, 255, 255));
        let op = SelectObject(hdc, pen as HGDIOBJ);
        let _ = MoveToEx(hdc, x + size * 28 / 100, y + size * 52 / 100, null_mut());
        let _ = LineTo(hdc, x + size * 44 / 100, y + size * 68 / 100);
        let _ = LineTo(hdc, x + size * 74 / 100, y + size * 34 / 100);
        SelectObject(hdc, op);
        let _ = DeleteObject(pen as HGDIOBJ);
    } else {
        fill_round_rect(hdc, r, px(4), th.card, th.muted, 1);
    }
}

unsafe fn draw_arrow(hdc: HDC, cx: i32, cy: i32, color: COLORREF, left: bool) {
    let pen = CreatePen(PS_SOLID, px(2).max(1), color);
    let op = SelectObject(hdc, pen as HGDIOBJ);
    let d = if left { -1 } else { 1 };
    let _ = MoveToEx(hdc, cx - d * px(2), cy - px(4), null_mut());
    let _ = LineTo(hdc, cx + d * px(2), cy);
    let _ = LineTo(hdc, cx - d * px(2), cy + px(4));
    SelectObject(hdc, op);
    let _ = DeleteObject(pen as HGDIOBJ);
}

fn paint_settings(hwnd: HWND) {
    let th = theme();
    let st = { core().status.lock().unwrap().clone() };
    let form = SFORM.with(|f| f.borrow().clone());
    unsafe {
        let mut ps: PAINTSTRUCT = zeroed();
        let hdc = BeginPaint(hwnd, &mut ps);
        let mut rc: RECT = zeroed();
        GetClientRect(hwnd, &mut rc);
        let (w, h) = (rc.right, rc.bottom);
        let mem = CreateCompatibleDC(hdc);
        let bmp = CreateCompatibleBitmap(hdc, w, h);
        let old = SelectObject(mem, bmp as HGDIOBJ);

        let bg_brush = CreateSolidBrush(th.bg);
        FillRect(mem, &rc, bg_brush);
        let _ = DeleteObject(bg_brush as HGDIOBJ);

        // Header logo.
        let logo = lrect(24, 16, 30, 30);
        fill_round_rect(mem, logo, px(9), th.accent, th.accent, 1);
        let glyph = RECT {
            left: logo.left + px(7),
            top: logo.top + px(9),
            right: logo.right - px(7),
            bottom: logo.bottom - px(8),
        };
        draw_envelope_glyph(mem, glyph, rgb(255, 255, 255), px(2));
        gdi_text(
            mem,
            "MailDock",
            24,
            FW_SEMIBOLD as i32,
            th.text,
            lrect(64, 10, 180, 30),
            DT_LEFT | DT_VCENTER | DT_SINGLELINE,
        );
        gdi_text(
            mem,
            "Проверка IMAP-почты",
            12,
            FW_NORMAL as i32,
            th.muted,
            lrect(64, 40, 156, 18),
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );

        // Theme selector.
        let tp = theme_pill_rect();
        fill_round_rect(mem, tp, px(16), th.card, th.border, 1);
        let theme_label = match form.theme_idx {
            1 => "Тема: светлая",
            2 => "Тема: тёмная",
            _ => "Тема: система",
        };
        gdi_text(
            mem,
            theme_label,
            12,
            FW_NORMAL as i32,
            th.text,
            RECT {
                left: tp.left + px(12),
                top: tp.top,
                right: tp.right - px(26),
                bottom: tp.bottom,
            },
            DT_LEFT | DT_VCENTER | DT_SINGLELINE,
        );
        draw_chevron(mem, tp.right - px(16), (tp.top + tp.bottom) / 2, th.muted);

        // Status pill.
        let pill = lrect(374, 18, 244, 32);
        fill_round_rect(mem, pill, px(16), th.card, th.border, 1);
        let dot_color = match st.kind {
            STATUS_OK => th.green,
            STATUS_ERROR => th.amber,
            _ => th.muted,
        };
        let dbrush = CreateSolidBrush(dot_color);
        let dpen = CreatePen(PS_SOLID, 1, dot_color);
        let dop = SelectObject(mem, dpen as HGDIOBJ);
        let dob = SelectObject(mem, dbrush as HGDIOBJ);
        let dcx = pill.left + px(16);
        let dcy = (pill.top + pill.bottom) / 2;
        let dr = px(4);
        let _ = Ellipse(mem, dcx - dr, dcy - dr, dcx + dr + 1, dcy + dr + 1);
        SelectObject(mem, dop);
        SelectObject(mem, dob);
        let _ = DeleteObject(dpen as HGDIOBJ);
        let _ = DeleteObject(dbrush as HGDIOBJ);
        let status_txt = settings_status_line(&st);
        let status_txt = status_txt.strip_prefix("Статус: ").unwrap_or(&status_txt);
        gdi_text(
            mem,
            status_txt,
            12,
            FW_NORMAL as i32,
            th.text,
            RECT {
                left: pill.left + px(28),
                top: pill.top,
                right: pill.right - px(12),
                bottom: pill.bottom,
            },
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );

        // Cards.
        for (rect, title) in [
            (lrect(22, 80, 596, 230), "IMAP-подключение"),
            (lrect(22, 322, 596, 182), "Папки для проверки"),
            (lrect(22, 516, 596, 176), "Проверка и уведомления"),
            (lrect(22, 704, 596, 134), "Виджет"),
        ] {
            fill_round_rect(mem, rect, px(14), th.card, th.border, 1);
            gdi_text(
                mem,
                title,
                15,
                FW_SEMIBOLD as i32,
                th.text,
                RECT {
                    left: rect.left + px(20),
                    top: rect.top + px(12),
                    right: rect.right - px(20),
                    bottom: rect.top + px(34),
                },
                DT_LEFT | DT_VCENTER | DT_SINGLELINE,
            );
        }

        // Folder card.
        let total = form.folders.len();
        let checked_count = form.checked.iter().filter(|b| **b).count();
        let pages = folder_pages(&form);
        let page = form.folder_page.min(pages.saturating_sub(1));
        let (hint, hint_color) = if form.folder_loading {
            ("Загрузка списка папок…".to_string(), th.muted)
        } else if let Some(err) = &form.folder_error {
            (format!("Ошибка: {}", truncate_chars(err, 72)), th.amber)
        } else if form.folders_loaded {
            if total == 0 {
                ("Папок не найдено".to_string(), th.muted)
            } else {
                (format!("Отмечено {} из {} · снимите галочки с ненужных папок", checked_count, total), th.muted)
            }
        } else {
            ("Нажмите «Получить папки», чтобы загрузить список с сервера".to_string(), th.muted)
        };
        gdi_text(
            mem,
            &hint,
            12,
            FW_NORMAL as i32,
            hint_color,
            folder_hint_rect(),
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );
        if form.folders_loaded && pages > 1 {
            let pr = folder_pager_rects();
            gdi_text(
                mem,
                &format!("{}/{}", page + 1, pages),
                12,
                FW_NORMAL as i32,
                th.muted,
                folder_page_text_rect(),
                DT_CENTER | DT_VCENTER | DT_SINGLELINE,
            );
            draw_arrow(
                mem,
                (pr[0].left + pr[0].right) / 2,
                (pr[0].top + pr[0].bottom) / 2,
                if page > 0 { th.text } else { th.border },
                true,
            );
            draw_arrow(
                mem,
                (pr[1].left + pr[1].right) / 2,
                (pr[1].top + pr[1].bottom) / 2,
                if page + 1 < pages { th.text } else { th.border },
                false,
            );
        }
        let lr = folder_list_rect();
        fill_round_rect(mem, lr, px(10), th.field, th.border, 1);
        if !form.folders_loaded {
            gdi_text(
                mem,
                "Список папок не загружен",
                13,
                FW_NORMAL as i32,
                th.muted,
                lr,
                DT_CENTER | DT_VCENTER | DT_SINGLELINE,
            );
        } else if total == 0 {
            gdi_text(
                mem,
                "Папок не найдено",
                13,
                FW_NORMAL as i32,
                th.muted,
                lr,
                DT_CENTER | DT_VCENTER | DT_SINGLELINE,
            );
        } else {
            let colw = (lr.right - lr.left - px(20) - px(12)) / 2;
            for row in 0..5 {
                for col in 0..2 {
                    let idx = page * 10 + row * 2 + col;
                    if idx >= total {
                        continue;
                    }
                    let cell_left = lr.left + px(10) + (col as i32) * (colw + px(12));
                    let cell_top = lr.top + px(3) + (row as i32) * px(20);
                    let cell_bottom = cell_top + px(20);
                    let cb = px(14);
                    let cbx = cell_left + px(2);
                    let cby = (cell_top + cell_bottom - cb) / 2;
                    let checked = form.checked.get(idx).copied().unwrap_or(false);
                    draw_checkbox(mem, &th, cbx, cby, cb, checked);
                    gdi_text(
                        mem,
                        &form.folders[idx].name,
                        13,
                        FW_NORMAL as i32,
                        th.text,
                        RECT {
                            left: cbx + cb + px(8),
                            top: cell_top,
                            right: cell_left + colw,
                            bottom: cell_bottom,
                        },
                        DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
                    );
                }
            }
        }

        // Field labels.
        let labels: [(usize, i32, i32, i32, &str); 7] = [
            (ID_HOST, 42, 118, 360, "IMAP-сервер"),
            (ID_PORT, 418, 118, 180, "Порт"),
            (ID_USER, 42, 176, 556, "Логин (email)"),
            (ID_PASS, 42, 234, 556, "Пароль (для Gmail, Яндекса и Mail.ru — пароль приложения)"),
            (ID_POLL, 42, 558, 150, "Интервал, сек (5–3600)"),
            (0, 208, 558, 390, "Действие при клике"),
            (ID_URL, 42, 620, 556, "URL сайта для открытия при клике"),
        ];
        for (_, x, y, w0, text) in labels {
            gdi_text(
                mem,
                text,
                12,
                FW_NORMAL as i32,
                th.muted,
                lrect(x, y, w0, 18),
                DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
            );
        }

        // Input backgrounds.
        for (id, fr) in field_rects() {
            let focused = form.focus == id;
            let border = if focused { th.accent } else { th.border };
            let bw = if focused { px(2) } else { 1 };
            fill_round_rect(mem, fr, px(10), th.field, border, bw);
        }

        // Click action selector.
        let ar = action_rect();
        fill_round_rect(mem, ar, px(10), th.field, th.border, 1);
        let action_label = CLICK_ACTIONS.get(form.click_idx).map(|a| a.1).unwrap_or("");
        gdi_text(
            mem,
            action_label,
            13,
            FW_NORMAL as i32,
            th.text,
            RECT {
                left: ar.left + px(12),
                top: ar.top,
                right: ar.right - px(32),
                bottom: ar.bottom,
            },
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );
        draw_chevron(mem, ar.right - px(20), (ar.top + ar.bottom) / 2, th.muted);

        // Anchor selector.
        let ar = anchor_rect();
        fill_round_rect(mem, ar, px(10), th.field, th.border, 1);
        let anchor_label = ANCHORS.get(form.anchor_idx).map(|a| a.1).unwrap_or("");
        gdi_text(
            mem,
            anchor_label,
            13,
            FW_NORMAL as i32,
            th.text,
            RECT {
                left: ar.left + px(12),
                top: ar.top,
                right: ar.right - px(32),
                bottom: ar.bottom,
            },
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );
        draw_chevron(mem, ar.right - px(20), (ar.top + ar.bottom) / 2, th.muted);
        gdi_text(
            mem,
            "Положение виджета",
            12,
            FW_NORMAL as i32,
            th.muted,
            lrect(42, 742, 280, 18),
            DT_LEFT | DT_VCENTER | DT_SINGLELINE,
        );

        // Toggles.
        let trs = toggle_rects();
        draw_toggle(
            mem,
            &th,
            trs[0],
            form.show,
            "Показывать виджет",
            lrect(406, 740, 192, 24),
        );
        draw_toggle(
            mem,
            &th,
            trs[1],
            form.autostart,
            "Запуск при входе в Windows",
            lrect(406, 782, 192, 24),
        );

        // Bottom status line.
        let line = settings_status_line(&st);
        gdi_text(
            mem,
            &line,
            12,
            FW_NORMAL as i32,
            th.muted,
            lrect(24, 852, 350, 36),
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );

        let _ = BitBlt(hdc, 0, 0, w, h, mem, 0, 0, SRCCOPY);
        let _ = SelectObject(mem, old);
        let _ = DeleteObject(bmp as HGDIOBJ);
        let _ = DeleteDC(mem);
        let _ = EndPaint(hwnd, &ps);
    }
}

unsafe fn draw_chevron(hdc: HDC, cx: i32, cy: i32, color: COLORREF) {
    let pen = CreatePen(PS_SOLID, px(2).max(1), color);
    let op = SelectObject(hdc, pen as HGDIOBJ);
    let _ = MoveToEx(hdc, cx - px(4), cy - px(2), null_mut());
    let _ = LineTo(hdc, cx, cy + px(2));
    let _ = LineTo(hdc, cx + px(4), cy - px(2));
    SelectObject(hdc, op);
    let _ = DeleteObject(pen as HGDIOBJ);
}

fn open_settings() {
    let existing = settings_hwnd();
    if !existing.is_null() && unsafe { IsWindow(existing) } != 0 {
        unsafe {
            ShowWindow(existing, SW_SHOW);
            let _ = SetForegroundWindow(existing);
        }
        return;
    }
    unsafe {
        let hinst = GetModuleHandleW(null());
        let style = WS_CAPTION | WS_SYSMENU | WS_CLIPCHILDREN;
        let mut rc = RECT {
            left: 0,
            top: 0,
            right: px(SW),
            bottom: px(SH),
        };
        let _ = AdjustWindowRectEx(&mut rc, style, 0, 0);
        let (w, h) = (rc.right - rc.left, rc.bottom - rc.top);
        let wa = work_area();
        let x = wa.left + ((wa.right - wa.left) - w).max(0) / 2;
        let y = wa.top + ((wa.bottom - wa.top) - h).max(0) / 2;
        let cls = wide(CLASS_SETTINGS);
        let title = wide("MailDock — настройки");
        let hwnd = CreateWindowExW(
            0,
            cls.as_ptr(),
            title.as_ptr(),
            style,
            x,
            y,
            w,
            h,
            null_mut(),
            null_mut(),
            hinst,
            null(),
        );
        if hwnd.is_null() {
            return;
        }
        SETTINGS.store(hwnd as isize, Ordering::SeqCst);
        let th = theme();
        let darkv: i32 = if th.dark { 1 } else { 0 };
        let _ = DwmSetWindowAttribute(
            hwnd,
            DWMWA_USE_IMMERSIVE_DARK_MODE as u32,
            &darkv as *const i32 as *const c_void,
            4,
        );
        let corner = DWMWCP_ROUND;
        let _ = DwmSetWindowAttribute(
            hwnd,
            DWMWA_WINDOW_CORNER_PREFERENCE as u32,
            &corner as *const i32 as *const c_void,
            4,
        );

        let cfg = core().cfg.lock().unwrap().clone();
        let anchor_idx = ANCHORS
            .iter()
            .position(|(k, _)| *k == normalize_anchor(&cfg.anchor))
            .unwrap_or(3);
        let click_idx = click_action_index(&cfg.click_action, &cfg.open_url);
        let saved_folders: Vec<FolderEntry> = cfg
            .folders
            .clone()
            .unwrap_or_default()
            .into_iter()
            .map(|name| FolderEntry { name, default_excluded: false })
            .collect();
        let folder_count = saved_folders.len();
        SFORM.with(|f| {
            *f.borrow_mut() = SForm {
                show: cfg.show_widget,
                autostart: cfg.autostart,
                anchor_idx,
                focus: 0,
                theme_idx: theme_mode_index(&cfg.theme),
                click_idx,
                folders: saved_folders,
                checked: vec![true; folder_count],
                folders_loaded: folder_count > 0,
                folder_loading: false,
                folder_error: None,
                folder_page: 0,
            }
        });
        FOLDER_FETCH_GEN.fetch_add(1, Ordering::SeqCst);
        *FOLDER_RESULT.get_or_init(|| Mutex::new(None)).lock().unwrap() = None;
        LAST_STATUS_LINE.with(|c| {
            let st = core().status.lock().unwrap().clone();
            *c.borrow_mut() = settings_status_line(&st);
        });

        let font = create_font(px(15), FW_NORMAL as i32);
        SETTINGS_FONT.store(font as isize, Ordering::SeqCst);
        let values: [(usize, String, bool); 6] = [
            (ID_HOST, cfg.imap_host.clone(), false),
            (ID_PORT, cfg.imap_port.to_string(), false),
            (ID_USER, cfg.imap_user.clone(), false),
            (ID_PASS, cfg.imap_password.clone(), true),
            (ID_POLL, cfg.poll_seconds.to_string(), false),
            (ID_URL, cfg.open_url.clone(), false),
        ];
        let edit_style = WS_CHILD | WS_VISIBLE | WS_TABSTOP | 0x0080;
        for (id, fr) in field_rects() {
            let Some((_, text, secret)) = values.iter().find(|(i, _, _)| *i == id) else {
                continue;
            };
            let tw = wide(text);
            let er = RECT {
                left: fr.left + px(12),
                top: fr.top + px(8),
                right: fr.right - px(12),
                bottom: fr.bottom - px(8),
            };
            let ctrl = CreateWindowExW(
                0,
                wide("EDIT").as_ptr(),
                tw.as_ptr(),
                edit_style | if *secret { 0x0020 } else { 0 },
                er.left,
                er.top,
                er.right - er.left,
                er.bottom - er.top,
                hwnd,
                id as HMENU,
                hinst,
                null(),
            );
            if !ctrl.is_null() && !font.is_null() {
                SendMessageW(ctrl, WM_SETFONT, font as WPARAM, 1);
            }
        }
        for (id, text, rect) in [
            (ID_CANCEL, "Отмена", lrect(388, 852, 88, 36)),
            (ID_SAVE, "Сохранить", lrect(486, 852, 132, 36)),
            (ID_FETCH, "Получить папки", folder_fetch_rect()),
        ] {
            let tw = wide(text);
            let btn = CreateWindowExW(
                0,
                wide("BUTTON").as_ptr(),
                tw.as_ptr(),
                WS_CHILD | WS_VISIBLE | WS_TABSTOP | 0x000B,
                rect.left,
                rect.top,
                rect.right - rect.left,
                rect.bottom - rect.top,
                hwnd,
                id as HMENU,
                hinst,
                null(),
            );
            if !btn.is_null() {
                if !font.is_null() {
                    SendMessageW(btn, WM_SETFONT, font as WPARAM, 1);
                }
                let bw = rect.right - rect.left;
                let bh = rect.bottom - rect.top;
                let rgn = CreateRoundRectRgn(0, 0, bw + 1, bh + 1, bh, bh);
                if !rgn.is_null() {
                    SetWindowRgn(btn, rgn, 1);
                }
            }
        }

        ShowWindow(hwnd, SW_SHOW);
        let _ = SetForegroundWindow(hwnd);
        // Focus the first empty field.
        for id in [ID_HOST, ID_USER, ID_PASS] {
            let h = GetDlgItem(hwnd, id as i32);
            if !h.is_null() && get_text(h).is_empty() {
                let _ = SetFocus(h);
                break;
            }
        }
    }
}

fn settings_save(hwnd: HWND) {
    let app = core();
    unsafe {
        let (host, port, user, pass) = match read_conn(hwnd) {
            Ok(v) => v,
            Err(e) => {
                MessageBoxW(hwnd, wide(&e).as_ptr(), wide("MailDock").as_ptr(), MB_OK | MB_ICONWARNING);
                return;
            }
        };
        let poll_s = get_text(GetDlgItem(hwnd, ID_POLL as i32)).trim().to_string();
        let url = get_text(GetDlgItem(hwnd, ID_URL as i32)).trim().to_string();
        let form = SFORM.with(|f| f.borrow().clone());
        let msg = |text: &str| {
            MessageBoxW(hwnd, wide(text).as_ptr(), wide("MailDock").as_ptr(), MB_OK | MB_ICONWARNING);
        };
        let Ok(poll) = poll_s.parse::<u64>() else {
            msg("Интервал проверки должен быть числом от 5 до 3600.");
            return;
        };
        if !(5..=3600).contains(&poll) {
            msg("Интервал проверки должен быть от 5 до 3600 секунд.");
            return;
        }
        if !url.is_empty() && !(url.starts_with("http://") || url.starts_with("https://")) {
            msg("Ссылка должна начинаться с http:// или https://");
            return;
        }
        let click_idx = form.click_idx.min(CLICK_ACTIONS.len() - 1);
        let click_action = CLICK_ACTIONS[click_idx].0.to_string();
        if click_action == "site" && url.is_empty() {
            msg("Укажите URL сайта или выберите другое действие при клике.");
            return;
        }
        if form.folder_loading {
            msg("Дождитесь загрузки списка папок.");
            return;
        }
        let old = app.cfg.lock().unwrap().clone();
        let folders = if form.folders_loaded {
            let chosen: Vec<String> = form
                .folders
                .iter()
                .zip(form.checked.iter())
                .filter(|(_, c)| **c)
                .map(|(f, _)| f.name.clone())
                .collect();
            if chosen.is_empty() {
                msg("Отметьте хотя бы одну папку для проверки.");
                return;
            }
            Some(chosen)
        } else {
            old.folders.clone()
        };
        let anchor = ANCHORS.get(form.anchor_idx).map(|a| a.0).unwrap_or("work-br").to_string();
        let theme_mode = match form.theme_idx {
            1 => "light",
            2 => "dark",
            _ => "auto",
        }
        .to_string();
        let new_cfg = Config {
            imap_host: host,
            imap_port: port,
            imap_user: user,
            imap_password: pass,
            poll_seconds: poll,
            open_url: url,
            click_action,
            anchor: anchor.clone(),
            theme: theme_mode,
            show_widget: form.show,
            autostart: form.autostart,
            exclude_flags: old.exclude_flags.clone(),
            exclude_names: old.exclude_names.clone(),
            folders,
        };
        let account_changed = old.imap_host.trim() != new_cfg.imap_host || old.imap_user.trim() != new_cfg.imap_user;
        if account_changed {
            let mut st = app.state.lock().unwrap();
            st.folders.clear();
            st.seen.clear();
            let _ = save_state(&app.state_path, &st);
        }
        if let Err(e) = save_config(&app.cfg_path, &new_cfg) {
            msg(&format!("Не удалось сохранить настройки: {e}"));
            return;
        }
        if old.autostart != new_cfg.autostart {
            apply_autostart(new_cfg.autostart);
        }
        *app.cfg.lock().unwrap() = new_cfg;
        FOLDER_FETCH_GEN.fetch_add(1, Ordering::SeqCst);
        set_widget_visible(form.show);
        if form.show {
            let h = widget_hwnd();
            if !h.is_null() {
                position_widget(h, &anchor);
                invalidate_widget();
            }
        }
            refresh_tray();
        restart_worker(app);
        let _ = DestroyWindow(hwnd);
    }
}

// ---------------------------------------------------------------------------
// Window procedures
// ---------------------------------------------------------------------------

unsafe extern "system" fn widget_proc(hwnd: HWND, msg: u32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    match msg {
        WM_PAINT => {
            paint_widget(hwnd);
            0
        }
        WM_ERASEBKGND => 1,
        WM_LBUTTONDOWN => {
            let mut pt: POINT = zeroed();
            GetCursorPos(&mut pt);
            let mut r: RECT = zeroed();
            GetWindowRect(hwnd, &mut r);
            DRAG.with(|d| {
                *d.borrow_mut() = Drag {
                    down: true,
                    moved: false,
                    start_x: pt.x,
                    start_y: pt.y,
                    win_x: r.left,
                    win_y: r.top,
                };
            });
            SetCapture(hwnd);
            0
        }
        WM_MOUSEMOVE => {
            let drag = DRAG.with(|d| {
                let mut d = d.borrow_mut();
                if !d.down {
                    return None;
                }
                let mut pt: POINT = zeroed();
                GetCursorPos(&mut pt);
                let dx = pt.x - d.start_x;
                let dy = pt.y - d.start_y;
                if !d.moved && dx.abs() + dy.abs() > px(4) {
                    d.moved = true;
                }
                if d.moved {
                    Some((d.win_x + dx, d.win_y + dy))
                } else {
                    None
                }
            });
            if let Some((x, y)) = drag {
                SetWindowPos(hwnd, HWND_TOPMOST, x, y, 0, 0, SWP_NOSIZE | SWP_NOACTIVATE);
            }
            0
        }
        WM_LBUTTONUP => {
            let (was_down, moved) = DRAG.with(|d| {
                let mut d = d.borrow_mut();
                let res = (d.down, d.moved);
                d.down = false;
                d.moved = false;
                res
            });
            ReleaseCapture();
            if was_down {
                if moved {
                    let mut r: RECT = zeroed();
                    GetWindowRect(hwnd, &mut r);
                    let anchor = nearest_anchor(r.left, r.top);
                    save_anchor(anchor);
                    position_widget(hwnd, anchor);
                                    refresh_tray();
                } else if !click_throttled() {
                    perform_click_action();
                }
            }
            0
        }
        WM_CAPTURECHANGED => {
            DRAG.with(|d| {
                let mut d = d.borrow_mut();
                d.down = false;
                d.moved = false;
            });
            0
        }
        WM_RBUTTONUP => {
            let mut pt: POINT = zeroed();
            GetCursorPos(&mut pt);
            show_menu(hwnd, pt.x, pt.y);
            0
        }
        WM_CONTEXTMENU => {
            let mut pt: POINT = zeroed();
            GetCursorPos(&mut pt);
            show_menu(hwnd, pt.x, pt.y);
            0
        }
        WM_MEASUREITEM => unsafe { menu_measure(lparam) },
        WM_DRAWITEM => unsafe { menu_draw_item(lparam) },
        _ => DefWindowProcW(hwnd, msg, wparam, lparam),
    }
}

unsafe extern "system" fn controller_proc(hwnd: HWND, msg: u32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    match msg {
        WM_TIMER => {
            match wparam {
                TIMER_WATCHDOG => watchdog(),
                TIMER_NOTIFY => process_notify_queue(),
                _ => {}
            }
            0
        }
        WM_SETTINGCHANGE => {
            refresh_theme();
            0
        }
        WM_TRAY => {
            let ev = (lparam as u32) & 0xFFFF;
            match ev {
                WM_RBUTTONUP | WM_CONTEXTMENU => {
                    let mut pt: POINT = zeroed();
                    GetCursorPos(&mut pt);
                    show_menu(hwnd, pt.x, pt.y);
                }
                WM_LBUTTONUP | NIN_BALLOONUSERCLICK | NIN_SELECT => {
                    perform_click_action();
                }
                _ => {}
            }
            0
        }
        WM_APP_MAIL => {
            on_mail();
            0
        }
        WM_APP_STATUS => {
            on_status();
            0
        }
        WM_APP_FOLDERS => {
            on_folders_result();
            0
        }
        WM_MEASUREITEM => unsafe { menu_measure(lparam) },
        WM_DRAWITEM => unsafe { menu_draw_item(lparam) },
        WM_CLOSE => {
            DestroyWindow(hwnd);
            0
        }
        WM_DESTROY => {
            KillTimer(hwnd, TIMER_WATCHDOG);
            KillTimer(hwnd, TIMER_NOTIFY);
            tray_remove(hwnd);
            let old = TRAY_HICON.swap(0, Ordering::SeqCst);
            if old != 0 {
                let _ = DestroyIcon(hwnd_from(old) as HICON);
            }
            let s = settings_hwnd();
            if !s.is_null() && IsWindow(s) != 0 {
                let _ = DestroyWindow(s);
            }
            let w = widget_hwnd();
            if !w.is_null() && IsWindow(w) != 0 {
                let _ = DestroyWindow(w);
            }
            PostQuitMessage(0);
            0
        }
        _ => DefWindowProcW(hwnd, msg, wparam, lparam),
    }
}

unsafe extern "system" fn settings_proc(hwnd: HWND, msg: u32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    match msg {
        WM_PAINT => {
            paint_settings(hwnd);
            0
        }
        WM_ERASEBKGND => 1,
        WM_CTLCOLOREDIT => {
            let hdc = wparam as HDC;
            let th = theme();
            SetTextColor(hdc, th.text);
            SetBkColor(hdc, th.field);
            field_brush(&th) as LRESULT
        }
        WM_CTLCOLORBTN => {
            let hdc = wparam as HDC;
            let th = theme();
            let id = GetDlgCtrlID(lparam as HWND) as usize;
            if id == ID_FETCH {
                SetBkColor(hdc, th.card);
                menu_brush(&th) as LRESULT
            } else {
                SetBkColor(hdc, th.bg);
                bg_brush(&th) as LRESULT
            }
        }
        WM_SETTINGCHANGE => {
            refresh_theme();
            0
        }
        WM_MEASUREITEM => menu_measure(lparam),
        WM_DRAWITEM => {
            let dis = &*(lparam as *const DrawItemStruct);
            if dis.ctl_type == ODT_MENU {
                return menu_draw_item(lparam);
            }
            let th = theme();
            let id = dis.ctl_id as usize;
            let pressed = dis.item_state & ODS_SELECTED != 0;
            let disabled = dis.item_state & (ODS_DISABLED | ODS_GRAYED) != 0;
            if id == ID_FETCH {
                let loading = SFORM.with(|f| f.borrow().folder_loading);
                let (fill, border, fg, text) = if loading || disabled {
                    (th.field, th.border, th.muted, if loading { "Загрузка…" } else { "Получить папки" })
                } else if pressed {
                    (th.accent, th.accent, rgb(255, 255, 255), "Получить папки")
                } else {
                    (th.field, th.accent, th.accent, "Получить папки")
                };
                fill_round_rect(dis.hdc, dis.rc_item, (dis.rc_item.bottom - dis.rc_item.top) / 2, fill, border, 1);
                gdi_text(
                    dis.hdc,
                    text,
                    12,
                    FW_SEMIBOLD as i32,
                    fg,
                    dis.rc_item,
                    DT_CENTER | DT_VCENTER | DT_SINGLELINE,
                );
                return 1;
            }
            let primary = id == ID_SAVE;
            let (fill, border, fg, text) = if primary {
                (
                    if pressed { th.accent_pressed } else { th.accent },
                    th.accent,
                    rgb(255, 255, 255),
                    "Сохранить",
                )
            } else {
                (
                    if pressed { th.field } else { th.card },
                    th.border,
                    th.text,
                    "Отмена",
                )
            };
            let radius = (dis.rc_item.bottom - dis.rc_item.top) / 2;
            fill_round_rect(dis.hdc, dis.rc_item, radius, fill, border, 1);
            gdi_text(
                dis.hdc,
                text,
                13,
                FW_SEMIBOLD as i32,
                fg,
                dis.rc_item,
                DT_CENTER | DT_VCENTER | DT_SINGLELINE,
            );
            1
        }
        WM_COMMAND => {
            let id = (wparam & 0xFFFF) as usize;
            let code = ((wparam >> 16) & 0xFFFF) as u32;
            match id {
                ID_SAVE => {
                    settings_save(hwnd);
                    return 0;
                }
                ID_CANCEL => {
                    let _ = DestroyWindow(hwnd);
                    return 0;
                }
                ID_FETCH => {
                    if code == 0 {
                        folder_fetch_start(hwnd);
                    }
                    return 0;
                }
                _ => {}
            }
            if field_rects().iter().any(|(fid, _)| *fid == id) {
                if code == 0x0100 {
                    SFORM.with(|f| f.borrow_mut().focus = id);
                    let _ = InvalidateRect(hwnd, null(), 0);
                } else if code == 0x0200 {
                    SFORM.with(|f| {
                        let mut f = f.borrow_mut();
                        if f.focus == id {
                            f.focus = 0;
                        }
                    });
                    let _ = InvalidateRect(hwnd, null(), 0);
                }
                return 0;
            }
            0
        }
        WM_MOUSEWHEEL => {
            let mut pt = POINT {
                x: (lparam & 0xFFFF) as i16 as i32,
                y: ((lparam >> 16) & 0xFFFF) as i16 as i32,
            };
            let _ = ScreenToClient(hwnd, &mut pt);
            let lr = folder_list_rect();
            if pt.x >= lr.left && pt.x < lr.right && pt.y >= lr.top && pt.y < lr.bottom {
                let mut changed = false;
                SFORM.with(|f| {
                    let mut f = f.borrow_mut();
                    if f.folders_loaded {
                        let pages = folder_pages(&f);
                        if pages > 1 {
                            let delta = ((wparam >> 16) as i16) as i32;
                            let cur = f.folder_page.min(pages - 1);
                            let next = if delta > 0 { cur.saturating_sub(1) } else { (cur + 1).min(pages - 1) };
                            if next != cur {
                                f.folder_page = next;
                                changed = true;
                            }
                        }
                    }
                });
                if changed {
                    let _ = InvalidateRect(hwnd, null(), 0);
                }
                return 0;
            }
            0
        }
        WM_LBUTTONDOWN => {
            let pt = POINT {
                x: (lparam & 0xFFFF) as i16 as i32,
                y: ((lparam >> 16) & 0xFFFF) as i16 as i32,
            };
            let inside = |r: RECT| pt.x >= r.left && pt.x < r.right && pt.y >= r.top && pt.y < r.bottom;
            if inside(theme_pill_rect()) {
                let cur = SFORM.with(|f| f.borrow().theme_idx);
                if let Some(idx) = show_theme_menu(hwnd, theme_pill_rect(), cur) {
                    SFORM.with(|f| f.borrow_mut().theme_idx = idx);
                    apply_dark(resolve_dark(idx));
                }
                return 0;
            }
            let thits = toggle_hit_rects();
            if inside(thits[0]) || inside(thits[1]) {
                let which = if inside(thits[0]) { 0 } else { 1 };
                SFORM.with(|f| {
                    let mut f = f.borrow_mut();
                    if which == 0 {
                        f.show = !f.show;
                    } else {
                        f.autostart = !f.autostart;
                    }
                });
                let _ = InvalidateRect(hwnd, null(), 0);
                return 0;
            }
            if inside(anchor_rect()) {
                let cur = SFORM.with(|f| f.borrow().anchor_idx);
                if let Some(idx) = pick_anchor(hwnd, anchor_rect(), cur) {
                    SFORM.with(|f| f.borrow_mut().anchor_idx = idx);
                    let _ = InvalidateRect(hwnd, null(), 0);
                }
                return 0;
            }
            if inside(action_rect()) {
                let cur = SFORM.with(|f| f.borrow().click_idx);
                if let Some(idx) = pick_click_action(hwnd, action_rect(), cur) {
                    SFORM.with(|f| f.borrow_mut().click_idx = idx);
                    let _ = InvalidateRect(hwnd, null(), 0);
                }
                return 0;
            }
            let lr = folder_list_rect();
            if inside(lr) {
                let mut changed = false;
                SFORM.with(|f| {
                    let mut f = f.borrow_mut();
                    if !f.folders_loaded {
                        return;
                    }
                    let total = f.folders.len();
                    let pages = folder_pages(&f);
                    let page = f.folder_page.min(pages.saturating_sub(1));
                    let colw = (lr.right - lr.left - px(20) - px(12)) / 2;
                    for row in 0..5 {
                        for col in 0..2 {
                            let idx = page * 10 + row * 2 + col;
                            if idx >= total {
                                continue;
                            }
                            let cell_left = lr.left + px(10) + (col as i32) * (colw + px(12));
                            let cell_top = lr.top + px(3) + (row as i32) * px(20);
                            if pt.x >= cell_left
                                && pt.x < cell_left + colw
                                && pt.y >= cell_top
                                && pt.y < cell_top + px(20)
                            {
                                if let Some(c) = f.checked.get_mut(idx) {
                                    *c = !*c;
                                    changed = true;
                                }
                            }
                        }
                    }
                });
                if changed {
                    let _ = InvalidateRect(hwnd, null(), 0);
                }
                return 0;
            }
            if SFORM.with(|f| {
                let b = f.borrow();
                b.folders_loaded && folder_pages(&b) > 1
            }) {
                let pr = folder_pager_rects();
                let mut changed = false;
                SFORM.with(|f| {
                    let mut f = f.borrow_mut();
                    let pages = folder_pages(&f);
                    if inside(pr[0]) {
                        if f.folder_page > 0 {
                            f.folder_page -= 1;
                            changed = true;
                        }
                    } else if inside(pr[1]) && f.folder_page + 1 < pages {
                        f.folder_page += 1;
                        changed = true;
                    }
                });
                if changed {
                    let _ = InvalidateRect(hwnd, null(), 0);
                    return 0;
                }
            }
            for (id, fr) in field_rects() {
                if inside(fr) {
                    let e = GetDlgItem(hwnd, id as i32);
                    if !e.is_null() {
                        let _ = SetFocus(e);
                    }
                    return 0;
                }
            }
            0
        }
        WM_CLOSE => {
            let _ = DestroyWindow(hwnd);
            0
        }
        WM_DESTROY => {
            SETTINGS.store(0, Ordering::SeqCst);
            FOLDER_FETCH_GEN.fetch_add(1, Ordering::SeqCst);
            let f = SETTINGS_FONT.swap(0, Ordering::SeqCst);
            if f != 0 {
                let _ = DeleteObject(hwnd_from(f));
            }
            let mode = theme_mode_index(&core().cfg.lock().unwrap().theme);
            apply_dark(resolve_dark(mode));
            0
        }
        _ => DefWindowProcW(hwnd, msg, wparam, lparam),
    }
}

fn load_app_icon(small: bool) -> HICON {
    unsafe {
        let hinst = GetModuleHandleW(null());
        let (cx, cy) = if small {
            (GetSystemMetrics(SM_CXSMICON), GetSystemMetrics(SM_CYSMICON))
        } else {
            (GetSystemMetrics(SM_CXICON), GetSystemMetrics(SM_CYICON))
        };
        LoadImageW(hinst, 1 as *const u16, IMAGE_ICON, cx, cy, LR_DEFAULTCOLOR) as HICON
    }
}

unsafe fn register_class(name: &str, proc: WNDPROC, hbr: HBRUSH, cursor: HCURSOR) -> u16 {
    let hinst = GetModuleHandleW(null());
    let name_w = wide(name);
    let mut wc: WNDCLASSEXW = zeroed();
    wc.cbSize = size_of::<WNDCLASSEXW>() as u32;
    wc.style = CS_HREDRAW | CS_VREDRAW;
    wc.lpfnWndProc = proc;
    wc.hInstance = hinst;
    wc.hIcon = load_app_icon(false);
    wc.hIconSm = load_app_icon(true);
    wc.hCursor = cursor;
    wc.hbrBackground = hbr;
    wc.lpszClassName = name_w.as_ptr();
    RegisterClassExW(&wc)
}

fn main() {
    unsafe {
        let _ = SetProcessDpiAwareness(2);
    }
    let dpi = unsafe { GetDpiForSystem() } as i32;
    DPI.store(if dpi >= 96 { dpi as isize } else { 96 }, Ordering::SeqCst);
    let dir = app_dir();
    let cfg_path = dir.join("config.json");
    let state_path = dir.join("state.json");
    let (cfg, _cfg_exists) = load_config(&cfg_path);
    let (state, _state_exists) = load_state(&state_path);
    let startup_dark = resolve_dark(theme_mode_index(&cfg.theme));
    let _ = THEME.set(Mutex::new(theme_for(startup_dark)));
    // Do not collide with an already running instance.
    let _ = std::fs::create_dir_all(&dir);
    let mutex = unsafe { CreateMutexW(null(), 0, wide("Local\\MailDockSingleton").as_ptr()) };
    if mutex.is_null() || unsafe { GetLastError() } == ERROR_ALREADY_EXISTS {
        return;
    }
    let _ = mutex;
    let show_widget_now = cfg.show_widget;
    let configured = cfg.is_configured();
    let app = App::new(cfg_path, state_path, cfg, state);
    let _ = CORE.set(app.clone());

    unsafe {
        let hinst = GetModuleHandleW(null());
        let arrow = LoadCursorW(null_mut(), IDC_ARROW);
        register_class(CLASS_CTRL, Some(controller_proc), null_mut(), arrow);
        register_class(CLASS_WIDGET, Some(widget_proc), null_mut(), arrow);
        register_class(CLASS_SETTINGS, Some(settings_proc), null_mut(), arrow);

        let cls = wide(CLASS_CTRL);
        let title = wide("MailDock");
        let ctrl = CreateWindowExW(
            0,
            cls.as_ptr(),
            title.as_ptr(),
            WS_OVERLAPPED,
            0,
            0,
            0,
            0,
            null_mut(),
            null_mut(),
            hinst,
            null(),
        );
        if ctrl.is_null() {
            return;
        }
        CTRL.store(ctrl as isize, Ordering::SeqCst);
        app.ctrl_hwnd.store(ctrl as isize, Ordering::SeqCst);

        let icon = make_tray_icon(false, false);
        TRAY_HICON.store(icon as isize, Ordering::SeqCst);
        tray_add(ctrl, icon, &tray_tip());
        SetTimer(ctrl, TIMER_WATCHDOG, 1000, None);
        SetTimer(ctrl, TIMER_NOTIFY, 900, None);

        if show_widget_now {
            create_widget();
        }
        if configured {
            restart_worker(&app);
        } else {
            open_settings();
        }
    }

    unsafe {
        let mut msg: MSG = zeroed();
        loop {
            let r = GetMessageW(&mut msg, null_mut(), 0, 0);
            if r <= 0 {
                break;
            }
            if msg.message == WM_KEYDOWN {
                let s = settings_hwnd();
                if !s.is_null() && IsWindow(s) != 0 && (msg.hwnd == s || IsChild(s, msg.hwnd) != 0) {
                    if msg.wParam == VK_ESCAPE as usize {
                        let _ = DestroyWindow(s);
                        continue;
                    }
                    if msg.wParam == VK_RETURN as usize {
                        SendMessageW(s, WM_COMMAND, ID_SAVE, 0);
                        continue;
                    }
                }
            }
            let _ = TranslateMessage(&msg);
            DispatchMessageW(&msg);
        }
    }
}
