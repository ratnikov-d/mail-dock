#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]

mod config;
mod mail;

use config::{app_dir, lang_en, load_config, load_state, save_config, save_state, set_lang_en, tr, Account, Config, ANCHORS};
use mail::{
    delete_message, fetch_folders, mark_read, restart_worker, App, FolderEntry, MailItem,
    STATUS_CONNECTING, STATUS_ERROR, STATUS_OK, WM_APP_MAIL, WM_APP_STATUS,
};
use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::ffi::c_void;
use std::mem::{size_of, zeroed};
use std::os::windows::process::CommandExt;
use std::ptr::{null, null_mut};
use std::sync::atomic::{AtomicBool, AtomicIsize, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant};
use windows_sys::Win32::Foundation::*;
use windows_sys::Win32::Graphics::Dwm::*;
use windows_sys::Win32::Graphics::Gdi::*;
use windows_sys::Win32::System::LibraryLoader::*;
use windows_sys::Win32::System::Registry::*;
use windows_sys::Win32::System::Threading::*;
use windows_sys::Win32::System::Time::SystemTimeToTzSpecificLocalTime;
use windows_sys::Win32::UI::Controls::*;
use windows_sys::Win32::UI::HiDpi::*;
use windows_sys::Win32::UI::Input::KeyboardAndMouse::*;
use windows_sys::Win32::UI::Shell::*;
use windows_sys::Win32::UI::WindowsAndMessaging::*;

const WM_TRAY: u32 = 0x8010;
const WM_APP_FOLDERS: u32 = 0x8003;
const WM_APP_ACTION: u32 = 0x8004;
const POPUP_ROW_H: i32 = 56;
const POPUP_REVEAL: i32 = 238;
const TRAY_ID: u32 = 1;
const TIMER_WATCHDOG: usize = 1;
const TIMER_NOTIFY: usize = 2;
const TIMER_HOVER_TIP: usize = 11;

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
const ID_RECENT: usize = 208;
const ID_NAME: usize = 209;
const ID_SAVE: usize = 211;
const ID_CANCEL: usize = 212;
const ID_FETCH: usize = 213;
const ID_APPLY: usize = 214;

const CLICK_ACTIONS: [(&str, &str); 3] = [
    ("site", "Открывать сайт"),
    ("settings", "Открывать настройки"),
    ("none", "Ничего не делать"),
];

const MAIL_STYLES: [(&str, &str); 2] = [("dot", "Точка"), ("count", "Цифра с количеством")];

const NOTIFY_MODES: [(&str, &str); 3] = [
    ("new", "Только о новых письмах"),
    ("all", "Обо всех непрочитанных"),
    ("off", "Без уведомлений"),
];

const BADGE_COLORS: [&str; 6] = ["auto", "green", "blue", "red", "purple", "amber"];

fn badge_color_label(i: usize) -> &'static str {
    match BADGE_COLORS.get(i).copied().unwrap_or("auto") {
        "green" => tr("Зелёный", "Green"),
        "blue" => tr("Синий", "Blue"),
        "red" => tr("Красный", "Red"),
        "purple" => tr("Фиолетовый", "Purple"),
        "amber" => tr("Янтарный", "Amber"),
        _ => tr("Авто (по панели)", "Auto (taskbar)"),
    }
}

fn badge_color_index(key: &str) -> usize {
    BADGE_COLORS.iter().position(|k| *k == key).unwrap_or(0)
}

fn badge_rgb(key: &str, dark_taskbar: bool) -> COLORREF {
    match key {
        "green" => if dark_taskbar { rgb(94, 211, 138) } else { rgb(22, 163, 74) },
        "blue" => if dark_taskbar { rgb(96, 165, 250) } else { rgb(37, 99, 235) },
        "red" => if dark_taskbar { rgb(248, 113, 113) } else { rgb(220, 38, 38) },
        "purple" => if dark_taskbar { rgb(167, 139, 250) } else { rgb(124, 58, 237) },
        "amber" => if dark_taskbar { rgb(251, 191, 36) } else { rgb(217, 119, 6) },
        _ => if dark_taskbar { rgb(94, 211, 138) } else { rgb(22, 163, 74) },
    }
}

fn pick_badge_color(owner: HWND, r: RECT, current: usize) -> Option<usize> {
    let mut m = PopupMenu::new();
    for i in 0..BADGE_COLORS.len() {
        m.item(i + 1, badge_color_label(i), i == current, false);
    }
    let (x, y) = menu_under(owner, r);
    let cmd = track_menu(&m, owner, x, y, TPM_LEFTALIGN | TPM_TOPALIGN);
    if cmd >= 1 && (cmd as usize) <= BADGE_COLORS.len() {
        Some((cmd - 1) as usize)
    } else {
        None
    }
}

fn click_action_label(i: usize) -> &'static str {
    match i {
        0 => tr("Открывать сайт", "Open website"),
        1 => tr("Открывать настройки", "Open settings"),
        _ => tr("Ничего не делать", "Do nothing"),
    }
}

fn mail_style_label(i: usize) -> &'static str {
    match i {
        0 => tr("Точка", "Dot"),
        _ => tr("Цифра с количеством", "Number"),
    }
}

fn notify_mode_label(i: usize) -> &'static str {
    match i {
        0 => tr("Только о новых письмах", "New mail only"),
        1 => tr("Обо всех непрочитанных", "All unread mail"),
        _ => tr("Без уведомлений", "No notifications"),
    }
}

fn anchor_text(key: &str) -> &'static str {
    match key {
        "work-tl" => tr("Рабочий стол: слева сверху", "Desktop: top left"),
        "work-tr" => tr("Рабочий стол: справа сверху", "Desktop: top right"),
        "work-bl" => tr("Рабочий стол: слева снизу", "Desktop: bottom left"),
        "work-br" => tr("Рабочий стол: справа снизу (над панелью задач)", "Desktop: bottom right (above taskbar)"),
        "task-l" => tr("Панель задач: слева", "Taskbar: left"),
        _ => tr("Панель задач: перед треем", "Taskbar: before tray"),
    }
}

const SW: i32 = 940;
const SH: i32 = 764;
const GITHUB_URL: &str = "https://github.com/ratnikov-d/mail-dock";
const APP_VERSION: &str = env!("CARGO_PKG_VERSION");

const GITHUB_POLY: [(f32, f32); 50] = [
    (0.500, 0.000), (0.305, 0.040), (0.146, 0.150), (0.039, 0.313), (0.005, 0.443),
    (0.003, 0.569), (0.044, 0.725), (0.129, 0.856), (0.248, 0.955), (0.362, 0.998),
    (0.376, 0.978), (0.376, 0.879), (0.298, 0.884), (0.248, 0.869), (0.133, 0.723),
    (0.183, 0.718), (0.270, 0.806), (0.325, 0.821), (0.378, 0.807), (0.410, 0.739),
    (0.277, 0.698), (0.202, 0.606), (0.184, 0.459), (0.234, 0.348), (0.224, 0.276),
    (0.239, 0.212), (0.298, 0.222), (0.376, 0.265), (0.491, 0.247), (0.626, 0.265),
    (0.704, 0.221), (0.764, 0.212), (0.779, 0.289), (0.769, 0.348), (0.814, 0.433),
    (0.818, 0.532), (0.800, 0.607), (0.748, 0.681), (0.674, 0.722), (0.592, 0.739),
    (0.623, 0.801), (0.625, 0.978), (0.653, 1.000), (0.797, 0.925), (0.927, 0.779),
    (0.994, 0.592), (0.995, 0.443), (0.932, 0.254), (0.806, 0.107), (0.633, 0.018),
];

fn footer_icon_rect() -> RECT {
    let ver = format!("MailDock v{}", APP_VERSION);
    let tw = unsafe { measure_text_width(&ver, 11, FW_NORMAL as i32) };
    let sw = unsafe { measure_text_width("·", 11, FW_NORMAL as i32) };
    let left = px(24) + tw + px(10) + sw + px(10);
    let size = px(16);
    RECT { left, top: px(731), right: left + size, bottom: px(731) + size }
}

fn footer_link_rect() -> RECT {
    let r = footer_icon_rect();
    RECT { left: r.left - px(4), top: r.top - px(4), right: r.right + px(4), bottom: r.bottom + px(4) }
}

const CLASS_CTRL: &str = "MailDockController";
const CLASS_WIDGET: &str = "MailDockWidget";
const CLASS_SETTINGS: &str = "MailDockSettings";
const CLASS_POPUP: &str = "MailDockMailPopup";
const CLASS_TIP: &str = "MailDockTip";
const CLASS_DROPDOWN: &str = "MailDockDropdown";

static CORE: OnceLock<Arc<App>> = OnceLock::new();
static DPI: AtomicIsize = AtomicIsize::new(96);
static CTRL: AtomicIsize = AtomicIsize::new(0);
static WIDGET: AtomicIsize = AtomicIsize::new(0);
static SETTINGS: AtomicIsize = AtomicIsize::new(0);
static POPUP: AtomicIsize = AtomicIsize::new(0);
static TIP: AtomicIsize = AtomicIsize::new(0);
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
static ACTION_RESULT: OnceLock<Mutex<Option<Result<(), String>>>> = OnceLock::new();
static FOLDER_FETCH_GEN: AtomicU64 = AtomicU64::new(0);
static GDI_PLUS_OK: AtomicBool = AtomicBool::new(false);

#[repr(C)]
struct GdiplusStartupInput {
    version: u32,
    callback: *const c_void,
    suppress_bg: i32,
    suppress_codecs: i32,
}

#[link(name = "gdiplus")]
extern "system" {
    fn GdiplusStartup(token: *mut usize, input: *const GdiplusStartupInput, output: *mut c_void) -> i32;
    fn GdipCreateFromHDC(hdc: HDC, graphics: *mut *mut c_void) -> i32;
    fn GdipDeleteGraphics(graphics: *mut c_void) -> i32;
    fn GdipSetSmoothingMode(graphics: *mut c_void, mode: i32) -> i32;
    fn GdipCreatePath(fill_mode: i32, path: *mut *mut c_void) -> i32;
    fn GdipAddPathArc(path: *mut c_void, x: f32, y: f32, w: f32, h: f32, start: f32, sweep: f32) -> i32;
    fn GdipAddPathRectangle(path: *mut c_void, x: f32, y: f32, w: f32, h: f32) -> i32;
    fn GdipClosePathFigure(path: *mut c_void) -> i32;
    fn GdipDeletePath(path: *mut c_void) -> i32;
    fn GdipCreateSolidFill(color: u32, brush: *mut *mut c_void) -> i32;
    fn GdipDeleteBrush(brush: *mut c_void) -> i32;
    fn GdipFillPath(graphics: *mut c_void, brush: *mut c_void, path: *mut c_void) -> i32;
    fn GdipCreatePen1(color: u32, width: f32, unit: i32, pen: *mut *mut c_void) -> i32;
    fn GdipDeletePen(pen: *mut c_void) -> i32;
    fn GdipDrawPath(graphics: *mut c_void, pen: *mut c_void, path: *mut c_void) -> i32;
    fn GdipCreateLineBrushFromRectWithAngle(
        rect: *const GpRectF,
        color1: u32,
        color2: u32,
        angle: f32,
        is_angle_scalable: i32,
        wrap_mode: i32,
        line_gradient: *mut *mut c_void,
    ) -> i32;
    fn GdipDrawArc(
        graphics: *mut c_void,
        pen: *mut c_void,
        x: f32,
        y: f32,
        w: f32,
        h: f32,
        start_angle: f32,
        sweep_angle: f32,
    ) -> i32;
    fn GdipFillPolygon(
        graphics: *mut c_void,
        brush: *mut c_void,
        points: *const GpPointF,
        count: i32,
        fill_mode: i32,
    ) -> i32;
}

#[repr(C)]
struct GpRectF {
    x: f32,
    y: f32,
    w: f32,
    h: f32,
}

#[repr(C)]
struct GpPointF {
    x: f32,
    y: f32,
}

#[derive(Clone, Copy)]
struct Theme {
    dark: bool,
    bg: COLORREF,
    bg_top: COLORREF,
    bg_bottom: COLORREF,
    card: COLORREF,
    card_top: COLORREF,
    card_bottom: COLORREF,
    field: COLORREF,
    border: COLORREF,
    text: COLORREF,
    muted: COLORREF,
    accent: COLORREF,
    accent2: COLORREF,
    accent_pressed: COLORREF,
    green: COLORREF,
    amber: COLORREF,
    hover: COLORREF,
}

fn theme_for(dark: bool) -> Theme {
    if dark {
        Theme {
            dark: true,
            bg: rgb(12, 14, 21),
            bg_top: rgb(19, 22, 33),
            bg_bottom: rgb(10, 12, 18),
            card: rgb(24, 27, 39),
            card_top: rgb(28, 32, 46),
            card_bottom: rgb(20, 23, 34),
            field: rgb(31, 35, 50),
            border: rgb(45, 51, 70),
            text: rgb(242, 244, 250),
            muted: rgb(141, 149, 173),
            accent: rgb(108, 123, 255),
            accent2: rgb(155, 140, 255),
            accent_pressed: rgb(86, 99, 232),
            green: rgb(94, 211, 138),
            amber: rgb(251, 191, 36),
            hover: rgb(36, 41, 58),
        }
    } else {
        Theme {
            dark: false,
            bg: rgb(238, 240, 247),
            bg_top: rgb(246, 247, 252),
            bg_bottom: rgb(232, 235, 245),
            card: rgb(255, 255, 255),
            card_top: rgb(255, 255, 255),
            card_bottom: rgb(248, 249, 253),
            field: rgb(243, 245, 251),
            border: rgb(220, 225, 238),
            text: rgb(23, 26, 38),
            muted: rgb(111, 120, 146),
            accent: rgb(85, 102, 245),
            accent2: rgb(139, 123, 255),
            accent_pressed: rgb(68, 84, 224),
            green: rgb(31, 165, 90),
            amber: rgb(217, 138, 6),
            hover: rgb(233, 237, 248),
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
struct AccountDraft {
    account: Account,
    folders: Vec<FolderEntry>,
    checked: Vec<bool>,
    folders_loaded: bool,
    folder_page: usize,
}

#[derive(Clone, Default)]
struct SForm {
    show: bool,
    autostart: bool,
    anchor_idx: usize,
    focus: usize,
    theme_idx: u8,
    lang_idx: usize,
    click_idx: usize,
    unread_idx: usize,
    badge_idx: usize,
    notify_idx: usize,
    accounts: Vec<AccountDraft>,
    account_idx: usize,
    scroll: i32,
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
    static LAST_CLICK: RefCell<Option<(Instant, i32, i32)>> = RefCell::new(None);
    static HOVER: Cell<bool> = Cell::new(false);
    static POPUP_HOVER: Cell<i32> = Cell::new(-1);
    static POPUP_SPIN: Cell<f32> = Cell::new(0.0);
    static POPUP_REFRESHING: Cell<bool> = Cell::new(false);
    static POPUP_SELECTED: Cell<i32> = Cell::new(-1);
    static POPUP_SLIDE: Cell<f32> = Cell::new(0.0);
    static POPUP_OPEN: Cell<bool> = Cell::new(false);
    static POPUP_ANIM_LAST: Cell<Option<Instant>> = Cell::new(None);
    static POPUP_REMOVING: Cell<i32> = Cell::new(-1);
    static POPUP_REMOVE_T: Cell<f32> = Cell::new(0.0);
    static POPUP_REMOVE_LAST: Cell<Option<Instant>> = Cell::new(None);
    static POPUP_REMOVE_KEY: RefCell<Option<(String, String, u32)>> = RefCell::new(None);
    static POPUP_CONFIRM: Cell<i32> = Cell::new(-1);
    static POPUP_CONFIRM_T: Cell<f32> = Cell::new(0.0);
    static POPUP_CONFIRM_LAST: Cell<Option<Instant>> = Cell::new(None);
    static POPUP_CONFIRM_CLOSING: Cell<bool> = Cell::new(false);
    static POPUP_VIS_T: Cell<f32> = Cell::new(0.0);
    static POPUP_VIS_LAST: Cell<Option<Instant>> = Cell::new(None);
    static POPUP_CLOSING: Cell<bool> = Cell::new(false);
    static POPUP_BASE_Y: Cell<i32> = Cell::new(0);
    static DD_ITEMS: RefCell<Vec<(String, bool)>> = RefCell::new(Vec::new());
    static DD_HOVER: Cell<i32> = Cell::new(0);
    static DD_RESULT: Cell<i32> = Cell::new(-2);
    static DD_FOCUS_BACK: Cell<isize> = Cell::new(0);
    static MENU_OPEN: Cell<bool> = Cell::new(false);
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
    let mut w: Vec<u16> = wide(s);
    let n = (w.len() - 1) as i32;
    let mut r = rc;
    let _ = DrawTextW(hdc, w.as_mut_ptr(), n, &mut r, flags | DT_NOPREFIX);
    SelectObject(hdc, of);
    let _ = DeleteObject(font as HGDIOBJ);
}

unsafe fn measure_text_width(s: &str, size: i32, weight: i32) -> i32 {
    let hdc = GetDC(null_mut());
    let font = create_font(px(size), weight);
    let old = SelectObject(hdc, font as HGDIOBJ);
    let mut w: Vec<u16> = wide(s);
    let mut rc = RECT { left: 0, top: 0, right: 0, bottom: 0 };
    DrawTextW(
        hdc,
        w.as_mut_ptr(),
        (w.len() - 1) as i32,
        &mut rc,
        DT_CALCRECT | DT_SINGLELINE | DT_NOPREFIX,
    );
    SelectObject(hdc, old);
    let _ = DeleteObject(font as HGDIOBJ);
    ReleaseDC(null_mut(), hdc);
    rc.right - rc.left
}

fn gdiplus_init() {
    let input = GdiplusStartupInput {
        version: 1,
        callback: null(),
        suppress_bg: 0,
        suppress_codecs: 0,
    };
    let mut token: usize = 0;
    let status = unsafe { GdiplusStartup(&mut token, &input, null_mut()) };
    GDI_PLUS_OK.store(status == 0, Ordering::SeqCst);
}

unsafe fn fill_round_rect_gdi(hdc: HDC, rc: RECT, radius: i32, fill: COLORREF, border: COLORREF, bw: i32) {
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

fn argb_color_a(c: COLORREF, alpha: u8) -> u32 {
    ((alpha as u32) << 24) | ((c & 0xFF) << 16) | (c & 0xFF00) | ((c >> 16) & 0xFF)
}

#[allow(clippy::too_many_arguments)]
unsafe fn paint_round_rect(
    hdc: HDC,
    rc: RECT,
    radius: i32,
    fill_top: COLORREF,
    fill_bottom: COLORREF,
    border: COLORREF,
    bw: i32,
    fill_alpha: u8,
    border_alpha: u8,
) {
    if rc.right <= rc.left || rc.bottom <= rc.top {
        return;
    }
    if !GDI_PLUS_OK.load(Ordering::SeqCst) {
        fill_round_rect_gdi(hdc, rc, radius, fill_top, border, bw);
        return;
    }
    let mut g: *mut c_void = null_mut();
    if GdipCreateFromHDC(hdc, &mut g) != 0 || g.is_null() {
        fill_round_rect_gdi(hdc, rc, radius, fill_top, border, bw);
        return;
    }
    let _ = GdipSetSmoothingMode(g, 4);
    let inset = bw.max(0) as f32 * 0.5;
    let x = rc.left as f32 + inset;
    let y = rc.top as f32 + inset;
    let w = (rc.right - rc.left) as f32 - inset * 2.0;
    let h = (rc.bottom - rc.top) as f32 - inset * 2.0;
    if w <= 0.0 || h <= 0.0 {
        let _ = GdipDeleteGraphics(g);
        return;
    }
    let r = (radius.max(0) as f32).min(w * 0.5).min(h * 0.5);
    let mut path: *mut c_void = null_mut();
    if GdipCreatePath(0, &mut path) == 0 && !path.is_null() {
        if r > 0.5 {
            let d = r * 2.0;
            let _ = GdipAddPathArc(path, x, y, d, d, 180.0, 90.0);
            let _ = GdipAddPathArc(path, x + w - d, y, d, d, 270.0, 90.0);
            let _ = GdipAddPathArc(path, x + w - d, y + h - d, d, d, 0.0, 90.0);
            let _ = GdipAddPathArc(path, x, y + h - d, d, d, 90.0, 90.0);
        } else {
            let _ = GdipAddPathRectangle(path, x, y, w, h);
        }
        let _ = GdipClosePathFigure(path);
        let mut brush: *mut c_void = null_mut();
        if fill_alpha > 0 {
            let created = if fill_top == fill_bottom {
                GdipCreateSolidFill(argb_color_a(fill_top, fill_alpha), &mut brush)
            } else {
                let rf = GpRectF {
                    x: rc.left as f32,
                    y: rc.top as f32,
                    w: (rc.right - rc.left) as f32,
                    h: (rc.bottom - rc.top) as f32,
                };
                GdipCreateLineBrushFromRectWithAngle(
                    &rf,
                    argb_color_a(fill_top, fill_alpha),
                    argb_color_a(fill_bottom, fill_alpha),
                    90.0,
                    0,
                    0,
                    &mut brush,
                )
            };
            if created == 0 && !brush.is_null() {
                let _ = GdipFillPath(g, brush, path);
                let _ = GdipDeleteBrush(brush);
            }
        }
        if bw > 0 && border_alpha > 0 {
            let mut pen: *mut c_void = null_mut();
            if GdipCreatePen1(argb_color_a(border, border_alpha), bw as f32, 2, &mut pen) == 0
                && !pen.is_null()
            {
                let _ = GdipDrawPath(g, pen, path);
                let _ = GdipDeletePen(pen);
            }
        }
        let _ = GdipDeletePath(path);
    }
    let _ = GdipDeleteGraphics(g);
}

unsafe fn fill_round_rect(hdc: HDC, rc: RECT, radius: i32, fill: COLORREF, border: COLORREF, bw: i32) {
    paint_round_rect(hdc, rc, radius, fill, fill, border, bw, 255, 255);
}

unsafe fn fill_round_rect_grad(
    hdc: HDC,
    rc: RECT,
    radius: i32,
    top: COLORREF,
    bottom: COLORREF,
    border: COLORREF,
    bw: i32,
) {
    paint_round_rect(hdc, rc, radius, top, bottom, border, bw, 255, 255);
}

unsafe fn fill_round_rect_alpha(hdc: HDC, rc: RECT, radius: i32, color: COLORREF, alpha: u8) {
    paint_round_rect(hdc, rc, radius, color, color, color, 0, alpha, 0);
}

unsafe fn fill_rect_grad(hdc: HDC, rc: RECT, top: COLORREF, bottom: COLORREF) {
    paint_round_rect(hdc, rc, 0, top, bottom, top, 0, 255, 0);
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

fn plural_ru(n: usize, one: &str, few: &str, many: &str) -> String {
    let n100 = n % 100;
    let n10 = n % 10;
    let form = if (11..=14).contains(&n100) {
        many
    } else {
        match n10 {
            1 => one,
            2..=4 => few,
            _ => many,
        }
    };
    format!("{} {}", n, form)
}

fn plural_en(n: usize, one: &str, many: &str) -> String {
    format!("{} {}", n, if n == 1 { one } else { many })
}

fn status_text(st: &mail::Status) -> String {
    match st.kind {
        STATUS_OK => {
            let mut s = if lang_en() {
                format!(
                    "IMAP works, {}, {}",
                    plural_en(st.accounts, "account", "accounts"),
                    plural_en(st.folders, "folder", "folders")
                )
            } else {
                format!(
                    "IMAP работает, {}, {}",
                    plural_ru(st.accounts, "ящик", "ящика", "ящиков"),
                    plural_ru(st.folders, "папка", "папки", "папок")
                )
            };
            if !st.folder_errors.is_empty() {
                s.push_str(&if lang_en() {
                    format!(", errors: {}", st.folder_errors.len())
                } else {
                    format!(", ошибок: {}", st.folder_errors.len())
                });
            }
            s
        }
        STATUS_ERROR => {
            let e = truncate_chars(st.error.as_deref().unwrap_or(tr("неизвестно", "unknown")), 120);
            if lang_en() {
                format!("Error: {e}")
            } else {
                format!("Ошибка: {e}")
            }
        }
        _ => tr("Подключение…", "Connecting…").into(),
    }
}

fn tray_tip() -> String {
    let app = core();
    let rt = app.runtime.lock().unwrap();
    let st = app.status.lock().unwrap().clone();
    let mut lines: Vec<String> = Vec::new();
    if rt.unread > 0 {
        lines.push(if lang_en() {
            format!("MailDock — unread: {}", rt.unread)
        } else {
            format!("MailDock — новых писем: {}", rt.unread)
        });
    } else {
        lines.push(tr("MailDock — новых писем нет", "MailDock — no unread mail").into());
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
        (px(34), px(44))
    } else {
        (px(46), px(38))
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

unsafe extern "system" fn collect_taskbar_child(h: HWND, l: LPARAM) -> BOOL {
    let v = &mut *(l as *mut Vec<HWND>);
    v.push(h);
    1
}

fn taskbar_strip_rects(tray: HWND) -> Vec<RECT> {
    let mut out = Vec::new();
    if tray.is_null() {
        return out;
    }
    unsafe {
        let mut kids: Vec<HWND> = Vec::new();
        EnumChildWindows(tray, Some(collect_taskbar_child), &mut kids as *mut Vec<HWND> as LPARAM);
        for child in kids {
            if IsWindowVisible(child) == 0 {
                continue;
            }
            let mut buf = [0u16; 128];
            let n = GetClassNameW(child, buf.as_mut_ptr(), buf.len() as i32);
            let name = String::from_utf16_lossy(&buf[..n.max(0) as usize]);
            if !name.ends_with(".Taskbar.Strip") {
                continue;
            }
            let mut r: RECT = zeroed();
            if GetWindowRect(child, &mut r) != 0 && r.right - r.left > 4 && r.bottom - r.top > 4 {
                out.push(r);
            }
        }
    }
    out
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
            let mut x = if left_side {
                bar.left + px(3)
            } else {
                tray_notify_rect()
                    .map(|r| r.left - px(4) - ww)
                    .unwrap_or(bar.right - px(6) - ww)
            };
            if left_side {
                let gap = px(4);
                let mut strips: Vec<RECT> = taskbar_strip_rects(tray_window())
                    .into_iter()
                    .filter(|r| {
                        r.right > bar.left && r.left < bar.right && r.bottom > bar.top && r.top < bar.bottom
                    })
                    .collect();
                strips.sort_by_key(|r| r.left);
                for r in strips {
                    if r.left < x + ww + gap && r.right > x - gap {
                        x = r.right + gap;
                    }
                }
            }
            let y = bar.top + ((bar.bottom - bar.top) - wh) / 2;
            (x, y)
        } else {
            let mut y = if left_side {
                bar.top + px(3)
            } else {
                bar.bottom - px(6) - wh
            };
            if left_side {
                let gap = px(4);
                let mut strips: Vec<RECT> = taskbar_strip_rects(tray_window())
                    .into_iter()
                    .filter(|r| {
                        r.right > bar.left && r.left < bar.right && r.bottom > bar.top && r.top < bar.bottom
                    })
                    .collect();
                strips.sort_by_key(|r| r.top);
                for r in strips {
                    if r.top < y + wh + gap && r.bottom > y - gap {
                        y = r.bottom + gap;
                    }
                }
            }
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

fn hover_color(bg: COLORREF, dark: bool) -> COLORREF {
    let r = (bg & 0xFF) as i32;
    let g = ((bg >> 8) & 0xFF) as i32;
    let b = ((bg >> 16) & 0xFF) as i32;
    if dark {
        rgb((r + 20).min(255) as u8, (g + 20).min(255) as u8, (b + 22).min(255) as u8)
    } else {
        rgb((r - 14).max(0) as u8, (g - 14).max(0) as u8, (b - 12).max(0) as u8)
    }
}

fn track_mouse_leave(hwnd: HWND) {
    let mut tme = TRACKMOUSEEVENT {
        cbSize: size_of::<TRACKMOUSEEVENT>() as u32,
        dwFlags: TME_LEAVE,
        hwndTrack: hwnd,
        dwHoverTime: 0,
    };
    unsafe {
        let _ = TrackMouseEvent(&mut tme);
    }
}

unsafe fn draw_sync_arrow(g: *mut c_void, cx: i32, cy: i32, r: i32, pen_w: i32, start: f32, sweep: f32, color: COLORREF) {
    let rf = GpRectF { x: (cx - r) as f32, y: (cy - r) as f32, w: (2 * r) as f32, h: (2 * r) as f32 };
    let mut pen: *mut c_void = null_mut();
    if GdipCreatePen1(argb_color_a(color, 255), pen_w.max(1) as f32, 2, &mut pen) != 0 || pen.is_null() {
        return;
    }
    let _ = GdipDrawArc(g, pen, rf.x, rf.y, rf.w, rf.h, start, sweep);
    let _ = GdipDeletePen(pen);
    let end_deg = start + sweep;
    let a = end_deg.to_radians();
    let rad = r as f32;
    let p0x = cx as f32 + rad * a.cos();
    let p0y = cy as f32 + rad * a.sin();
    let tx = (end_deg + 90.0).to_radians();
    let dx = tx.cos();
    let dy = tx.sin();
    let nx = -dy;
    let ny = dx;
    let len = rad * 0.95;
    let half = rad * 0.62;
    let bx = p0x - dx * rad * 0.12;
    let by = p0y - dy * rad * 0.12;
    let tri = [
        GpPointF { x: p0x + dx * len, y: p0y + dy * len },
        GpPointF { x: bx + nx * half, y: by + ny * half },
        GpPointF { x: bx - nx * half, y: by - ny * half },
    ];
    let mut brush: *mut c_void = null_mut();
    if GdipCreateSolidFill(argb_color_a(color, 255), &mut brush) == 0 && !brush.is_null() {
        let _ = GdipFillPolygon(g, brush, tri.as_ptr(), 3, 0);
        let _ = GdipDeleteBrush(brush);
    }
}

unsafe fn draw_refresh_glyph(
    hdc: HDC,
    cx: i32,
    cy: i32,
    r: i32,
    color1: COLORREF,
    color2: COLORREF,
    pen_w: i32,
    angle: f32,
) {
    if !GDI_PLUS_OK.load(Ordering::SeqCst) {
        return;
    }
    let mut g: *mut c_void = null_mut();
    if GdipCreateFromHDC(hdc, &mut g) != 0 || g.is_null() {
        return;
    }
    let _ = GdipSetSmoothingMode(g, 4);
    draw_sync_arrow(g, cx, cy, r, pen_w, 205.0 + angle, 115.0, color1);
    draw_sync_arrow(g, cx, cy, r, pen_w, 25.0 + angle, 115.0, color2);
    let _ = GdipDeleteGraphics(g);
}

fn paint_widget(hwnd: HWND) {
    enum Indicator {
        None,
        Dot(COLORREF),
        Badge(String, COLORREF),
    }

    let app = core();
    let (unread, kind, style, anchor, badge_key) = {
        let rt = app.runtime.lock().unwrap();
        let st = app.status.lock().unwrap();
        let cfg = app.cfg.lock().unwrap();
        (
            rt.unread,
            st.kind,
            cfg.unread_style.clone(),
            normalize_anchor(&cfg.anchor),
            cfg.badge_color.clone(),
        )
    };
    let taskbar = is_taskbar_anchor(anchor);
    let hovered = HOVER.with(|c| c.get());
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

        let (bg, fg, green, amber) = if taskbar {
            (look.bg, look.fg, badge_rgb(&badge_key, look.dark), look.amber)
        } else {
            (th.card, th.text, badge_rgb(&badge_key, th.dark), th.amber)
        };

        if taskbar {
            let brush = CreateSolidBrush(bg);
            FillRect(mem, &rc, brush);
            let _ = DeleteObject(brush as HGDIOBJ);
            if hovered {
                let hr = RECT { left: 0, top: 0, right: w, bottom: h };
                let hc = hover_color(bg, look.dark);
                fill_round_rect(mem, hr, px(8), hc, hc, 1);
            }
        } else {
            let (fill_top, fill_bottom) = if hovered {
                (th.field, th.field)
            } else {
                (th.card_top, th.card_bottom)
            };
            fill_round_rect_grad(
                mem,
                RECT { left: 0, top: 0, right: w, bottom: h },
                px(19),
                fill_top,
                fill_bottom,
                if hovered { th.accent } else { th.border },
                1,
            );
        }

        let indicator = if unread > 0 {
            if style == "dot" {
                Indicator::Dot(green)
            } else {
                Indicator::Badge(if unread > 99 { "99+".to_string() } else { unread.to_string() }, green)
            }
        } else if kind == STATUS_ERROR {
            Indicator::Badge("!".to_string(), amber)
        } else {
            Indicator::None
        };
        let has_indicator = !matches!(indicator, Indicator::None);

        // Envelope icon.
        let (iw, ih) = if taskbar { (px(18), px(13)) } else { (px(22), px(15)) };
        let ix = (w - iw) / 2 - if has_indicator { px(2) } else { 0 };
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

        match &indicator {
            Indicator::None => {}
            Indicator::Dot(color) => {
                let d = px(if taskbar { 9 } else { 11 });
                let right = ix + iw + px(4);
                let left = right - d;
                let top = iy - px(2);
                let brush = CreateSolidBrush(*color);
                let dpen = CreatePen(PS_SOLID, 1, *color);
                let dop = SelectObject(mem, dpen as HGDIOBJ);
                let dob = SelectObject(mem, brush as HGDIOBJ);
                let _ = Ellipse(mem, left, top, left + d, top + d);
                SelectObject(mem, dop);
                SelectObject(mem, dob);
                let _ = DeleteObject(dpen as HGDIOBJ);
                let _ = DeleteObject(brush as HGDIOBJ);
            }
            Indicator::Badge(text, color) => {
                let d = px(if taskbar { 14 } else { 15 });
                let font = create_font(px(if taskbar { 9 } else { 10 }), FW_SEMIBOLD as i32);
                let old_font = SelectObject(mem, font as HGDIOBJ);
                let mut tw: Vec<u16> = wide(text);
                let tlen = (tw.len() - 1) as i32;
                let mut calc = RECT { left: 0, top: 0, right: 0, bottom: 0 };
                let _ = DrawTextW(
                    mem,
                    tw.as_mut_ptr(),
                    tlen,
                    &mut calc,
                    DT_CALCRECT | DT_SINGLELINE | DT_NOPREFIX,
                );
                let text_w = calc.right - calc.left;
                let bw = d.max(text_w + px(if taskbar { 6 } else { 8 }));
                let right = ix + iw + px(5);
                let left = right - bw;
                let top = iy - px(4);
                let bottom = top + d;
                fill_round_rect(mem, RECT { left, top, right, bottom }, d / 2, *color, *color, 1);
                SetBkMode(mem, TRANSPARENT as i32);
                let text_color = if luma(*color) > 140 { rgb(13, 30, 21) } else { rgb(255, 255, 255) };
                SetTextColor(mem, text_color);
                let mut trc = RECT { left, top, right, bottom };
                let _ = DrawTextW(
                    mem,
                    tw.as_ptr(),
                    tlen,
                    &mut trc,
                    DT_CENTER | DT_VCENTER | DT_SINGLELINE | DT_NOPREFIX,
                );
                let _ = SelectObject(mem, old_font);
                let _ = DeleteObject(font as HGDIOBJ);
            }
        }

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
        let owner = tray_window();
        let hwnd = CreateWindowExW(
            WS_EX_TOPMOST | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE,
            cls.as_ptr(),
            title.as_ptr(),
            WS_POPUP,
            x,
            y,
            w,
            h,
            owner,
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

fn is_double_click(x: i32, y: i32) -> bool {
    LAST_CLICK.with(|c| {
        let now = Instant::now();
        let mut c = c.borrow_mut();
        let limit = unsafe { GetDoubleClickTime() } as u64;
        let wx = unsafe { GetSystemMetrics(SM_CXDOUBLECLK) }.max(4);
        let wy = unsafe { GetSystemMetrics(SM_CYDOUBLECLK) }.max(4);
        if let Some((t, lx, ly)) = *c {
            if now.duration_since(t) <= Duration::from_millis(limit.max(200))
                && (x - lx).abs() <= wx
                && (y - ly).abs() <= wy
            {
                *c = None;
                return true;
            }
        }
        *c = Some((now, x, y));
        false
    })
}

fn handle_single_click(from_widget: bool) {
    if MENU_OPEN.with(|c| c.get()) {
        return;
    }
    let app = core();
    let configured = app.cfg.lock().unwrap().is_configured();
    if !configured {
        open_settings();
        return;
    }
    let p = popup_hwnd();
    if !p.is_null() && unsafe { IsWindow(p) } != 0 {
        if POPUP_CLOSING.with(|c| c.get()) {
            close_popup();
        } else {
            restart_worker(app);
            invalidate_popup();
            return;
        }
    }
    restart_worker(app);
    show_mail_popup(from_widget);
}

fn click_site_url() -> String {
    let newest = {
        let rt = core().runtime.lock().unwrap();
        rt.latest
            .iter()
            .find(|m| !m.web_url.trim().is_empty())
            .map(|m| m.web_url.trim().to_string())
    };
    if let Some(u) = newest {
        return u;
    }
    let cfg = core().cfg.lock().unwrap();
    cfg.all_accounts()
        .into_iter()
        .find_map(|a| {
            let u = a.web_url.trim();
            if u.is_empty() {
                None
            } else {
                Some(u.to_string())
            }
        })
        .unwrap_or_default()
}

fn perform_click_action() {
    let action = effective_click_action();
    match action {
        "site" => {
            let url = click_site_url();
            if !url.is_empty() {
                open_url(&url);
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

fn raise_widget() {
    let w = widget_hwnd();
    if !w.is_null() && unsafe { IsWindow(w) } != 0 {
        unsafe {
            SetWindowPos(
                w,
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

fn track_menu(m: &PopupMenu, owner: HWND, x: i32, y: i32, flags: u32) -> u32 {
    if m.menu.is_null() {
        return 0;
    }
    menu_apply_style(m);
    unsafe {
        let _ = SetForegroundWindow(owner);
        MENU_OPEN.with(|c| c.set(true));
        let cmd = TrackPopupMenuEx(m.menu, flags | TPM_RETURNCMD | TPM_NONOTIFY, x, y, owner, null()) as u32;
        MENU_OPEN.with(|c| c.set(false));
        let _ = PostMessageW(owner, WM_NULL, 0, 0);
        let w = widget_hwnd();
        if owner == w || owner == ctrl_hwnd() {
            raise_widget();
        }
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
    let mut w: Vec<u16> = wide(&e.text);
    let mut rc = RECT { left: 0, top: 0, right: 0, bottom: 0 };
    DrawTextW(hdc, w.as_mut_ptr(), (w.len() - 1) as i32, &mut rc, DT_CALCRECT | DT_SINGLELINE | DT_NOPREFIX);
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
        fill_round_rect(dis.hdc, hr, px(8), th.hover, th.hover, 1);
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
    show_menu_ex(owner, x, y, TPM_RIGHTBUTTON);
}

fn show_menu_ex(owner: HWND, x: i32, y: i32, flags: u32) {
    close_popup();
    hide_tip();
    LAST_CLICK.with(|c| *c.borrow_mut() = None);
    let app = core();
    let cfg = app.cfg.lock().unwrap().clone();
    let mut m = PopupMenu::new();
    m.item(ID_OPEN as usize, tr("Открыть почту", "Open mail"), false, cfg.open_url.trim().is_empty());
    m.item(ID_SETTINGS as usize, tr("Настройки…", "Settings…"), false, false);
    m.item(ID_TOGGLE_WIDGET as usize, tr("Показывать виджет", "Show widget"), cfg.show_widget, false);
    m.item(ID_CHECK_NOW as usize, tr("Проверить сейчас", "Check now"), false, cfg.imap_host.trim().is_empty());
    m.separator();
    m.item(ID_AUTOSTART as usize, tr("Запускать при входе в Windows", "Start with Windows"), cfg.autostart, false);
    m.separator();
    m.item(ID_EXIT as usize, tr("Выход", "Exit"), false, false);
    let cmd = track_menu(&m, owner, x, y, flags);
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

fn paint_dropdown(hwnd: HWND) {
    let th = theme();
    let items = DD_ITEMS.with(|v| v.borrow().clone());
    let hover = DD_HOVER.with(|c| c.get());
    unsafe {
        let mut ps: PAINTSTRUCT = zeroed();
        let hdc = BeginPaint(hwnd, &mut ps);
        let mut rc: RECT = zeroed();
        GetClientRect(hwnd, &mut rc);
        let (w, h) = (rc.right, rc.bottom);
        let mem = CreateCompatibleDC(hdc);
        let bmp = CreateCompatibleBitmap(hdc, w, h);
        let old = SelectObject(mem, bmp as HGDIOBJ);
        fill_round_rect_grad(mem, RECT { left: 0, top: 0, right: w, bottom: h }, px(12), th.card_top, th.card_bottom, th.border, 1);
        let pad = px(6);
        let row_h = px(34);
        for (i, (text, checked)) in items.iter().enumerate() {
            let top = pad + i as i32 * row_h;
            let row = RECT { left: px(4), top, right: w - px(4), bottom: top + row_h };
            if i as i32 == hover {
                fill_round_rect(mem, row, px(8), th.hover, th.hover, 1);
            }
            if *checked {
                let pen = CreatePen(PS_SOLID, px(2).max(2), th.accent);
                let op = SelectObject(mem, pen as HGDIOBJ);
                let x = px(16);
                let cy = (top + top + row_h) / 2;
                let _ = MoveToEx(mem, x, cy, null_mut());
                let _ = LineTo(mem, x + px(4), cy + px(5));
                let _ = LineTo(mem, x + px(12), cy - px(5));
                SelectObject(mem, op);
                let _ = DeleteObject(pen as HGDIOBJ);
            }
            gdi_text(
                mem,
                text,
                13,
                FW_NORMAL as i32,
                th.text,
                RECT { left: px(36), top, right: w - px(12), bottom: top + row_h },
                DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
            );
        }
        let _ = BitBlt(hdc, 0, 0, w, h, mem, 0, 0, SRCCOPY);
        let _ = SelectObject(mem, old);
        let _ = DeleteObject(bmp as HGDIOBJ);
        let _ = DeleteDC(mem);
        let _ = EndPaint(hwnd, &ps);
    }
}

fn dd_finish(hwnd: HWND, result: i32) {
    DD_RESULT.with(|c| c.set(result));
    unsafe {
        if GetCapture() == hwnd {
            ReleaseCapture();
        }
        let _ = DestroyWindow(hwnd);
    }
}

fn dd_index_at(hwnd: HWND, y: i32) -> i32 {
    let mut rc: RECT = unsafe { zeroed() };
    unsafe {
        GetClientRect(hwnd, &mut rc);
    }
    let pad = px(6);
    let row_h = px(34);
    let n = DD_ITEMS.with(|v| v.borrow().len()) as i32;
    if y < pad {
        return -1;
    }
    let idx = (y - pad) / row_h;
    if idx >= 0 && idx < n {
        idx
    } else {
        -1
    }
}

unsafe extern "system" fn dropdown_proc(hwnd: HWND, msg: u32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    match msg {
        WM_PAINT => {
            paint_dropdown(hwnd);
            0
        }
        WM_ERASEBKGND => 1,
        WM_MOUSEMOVE => {
            let y = ((lparam >> 16) & 0xFFFF) as i16 as i32;
            let idx = dd_index_at(hwnd, y);
            if idx >= 0 && DD_HOVER.with(|c| c.replace(idx)) != idx {
                let _ = InvalidateRect(hwnd, null(), 0);
            }
            0
        }
        WM_LBUTTONDOWN => {
            let x = (lparam & 0xFFFF) as i16 as i32;
            let y = ((lparam >> 16) & 0xFFFF) as i16 as i32;
            let mut rc: RECT = zeroed();
            GetClientRect(hwnd, &mut rc);
            if x >= 0 && x < rc.right && y >= 0 && y < rc.bottom {
                let idx = dd_index_at(hwnd, y);
                if idx >= 0 {
                    dd_finish(hwnd, idx);
                    return 0;
                }
            }
            dd_finish(hwnd, -1);
            0
        }
        WM_RBUTTONDOWN => {
            dd_finish(hwnd, -1);
            0
        }
        WM_KEYDOWN => {
            let n = DD_ITEMS.with(|v| v.borrow().len()) as i32;
            let cur = DD_HOVER.with(|c| c.get()).clamp(0, (n - 1).max(0));
            let next = match wparam as u16 {
                VK_ESCAPE => {
                    dd_finish(hwnd, -1);
                    return 0;
                }
                VK_RETURN => {
                    dd_finish(hwnd, cur);
                    return 0;
                }
                VK_UP => (cur - 1 + n) % n,
                VK_DOWN => (cur + 1) % n,
                VK_HOME => 0,
                VK_END => n - 1,
                _ => cur,
            };
            if next != cur {
                DD_HOVER.with(|c| c.set(next));
                let _ = InvalidateRect(hwnd, null(), 0);
            }
            0
        }
        WM_DESTROY => {
            if GetCapture() == hwnd {
                ReleaseCapture();
            }
            0
        }
        _ => DefWindowProcW(hwnd, msg, wparam, lparam),
    }
}

fn show_dropdown(owner: HWND, r: RECT, items: Vec<(String, bool)>, current: usize) -> Option<usize> {
    if items.is_empty() {
        return None;
    }
    let mut maxw = 0i32;
    for (text, _) in &items {
        maxw = maxw.max(unsafe { measure_text_width(text, 13, FW_NORMAL as i32) });
    }
    let minw = (r.right - r.left).max(px(150));
    let w = (maxw + px(54)).max(minw).min(px(460));
    let row_h = px(34);
    let h = items.len() as i32 * row_h + px(12);
    let sw = unsafe { GetSystemMetrics(SM_CXSCREEN) };
    let sh = unsafe { GetSystemMetrics(SM_CYSCREEN) };
    let mut pt = POINT { x: r.left, y: r.bottom + px(4) };
    unsafe {
        ClientToScreen(owner, &mut pt);
    }
    let mut x = pt.x;
    if x + w > sw - px(8) {
        x = (sw - w - px(8)).max(px(8));
    }
    let mut y = pt.y;
    if y + h > sh - px(8) {
        let mut top = POINT { x: r.left, y: r.top - px(4) };
        unsafe {
            ClientToScreen(owner, &mut top);
        }
        y = (top.y - h).max(px(8));
    }
    x = x.clamp(px(8), (sw - w - px(8)).max(px(8)));
    y = y.clamp(px(8), (sh - h - px(8)).max(px(8)));
    let cur = current.min(items.len() - 1);
    DD_ITEMS.with(|v| *v.borrow_mut() = items);
    DD_HOVER.with(|c| c.set(cur as i32));
    DD_RESULT.with(|c| c.set(-2));
    let prev_focus = unsafe { GetFocus() };
    DD_FOCUS_BACK.with(|c| c.set(prev_focus as isize));
    let hwnd = unsafe {
        let hinst = GetModuleHandleW(null());
        let cls = wide(CLASS_DROPDOWN);
        let title = wide("MailDock");
        let hwnd = CreateWindowExW(
            WS_EX_TOPMOST | WS_EX_TOOLWINDOW,
            cls.as_ptr(),
            title.as_ptr(),
            WS_POPUP,
            x,
            y,
            w,
            h,
            owner,
            null_mut(),
            hinst,
            null(),
        );
        if hwnd.is_null() {
            return None;
        }
        let rgn = CreateRoundRectRgn(0, 0, w + 1, h + 1, px(24), px(24));
        if !rgn.is_null() {
            SetWindowRgn(hwnd, rgn, 1);
        }
        let corner = DWMWCP_ROUND;
        let _ = DwmSetWindowAttribute(
            hwnd,
            DWMWA_WINDOW_CORNER_PREFERENCE as u32,
            &corner as *const i32 as *const c_void,
            4,
        );
        ShowWindow(hwnd, SW_SHOWNA);
        let _ = SetFocus(hwnd);
        SetCapture(hwnd);
        hwnd
    };
    let mut msg: MSG = unsafe { zeroed() };
    loop {
        let ok = unsafe { GetMessageW(&mut msg, null_mut(), 0, 0) };
        if ok <= 0 {
            break;
        }
        unsafe {
            TranslateMessage(&msg);
            DispatchMessageW(&msg);
        }
        if DD_RESULT.with(|c| c.get()) != -2 {
            break;
        }
    }
    unsafe {
        if IsWindow(hwnd) != 0 {
            let _ = DestroyWindow(hwnd);
        }
        let pf = hwnd_from(DD_FOCUS_BACK.with(|c| c.get()));
        if !pf.is_null() && IsWindow(pf) != 0 {
            let _ = SetFocus(pf);
        }
    }
    let res = DD_RESULT.with(|c| c.get());
    if res >= 0 {
        Some(res as usize)
    } else {
        None
    }
}

fn show_theme_menu(owner: HWND, r: RECT, current: u8) -> Option<u8> {
    let labels = [
        tr("Как в системе", "System"),
        tr("Светлая", "Light"),
        tr("Тёмная", "Dark"),
    ];
    let items: Vec<(String, bool)> = labels
        .iter()
        .enumerate()
        .map(|(i, l)| (l.to_string(), i as u8 == current))
        .collect();
    show_dropdown(owner, r, items, current as usize).map(|i| i as u8)
}

fn pick_anchor(owner: HWND, r: RECT, current: usize) -> Option<usize> {
    let items: Vec<(String, bool)> = ANCHORS
        .iter()
        .enumerate()
        .map(|(i, (key, _))| (anchor_text(key).to_string(), i == current))
        .collect();
    show_dropdown(owner, r, items, current)
}

fn pick_click_action(owner: HWND, r: RECT, current: usize) -> Option<usize> {
    let items: Vec<(String, bool)> = (0..CLICK_ACTIONS.len())
        .map(|i| (click_action_label(i).to_string(), i == current))
        .collect();
    show_dropdown(owner, r, items, current)
}

fn mail_style_index(mode: &str) -> usize {
    match mode {
        "dot" => 0,
        _ => 1,
    }
}

fn pick_mail_style(owner: HWND, r: RECT, current: usize) -> Option<usize> {
    let items: Vec<(String, bool)> = (0..MAIL_STYLES.len())
        .map(|i| (mail_style_label(i).to_string(), i == current))
        .collect();
    show_dropdown(owner, r, items, current)
}

fn notify_mode_index(mode: &str) -> usize {
    match mode {
        "all" => 1,
        "off" => 2,
        _ => 0,
    }
}

fn pick_notify_mode(owner: HWND, r: RECT, current: usize) -> Option<usize> {
    let items: Vec<(String, bool)> = (0..NOTIFY_MODES.len())
        .map(|i| (notify_mode_label(i).to_string(), i == current))
        .collect();
    show_dropdown(owner, r, items, current)
}

fn pick_language(owner: HWND, r: RECT, current: usize) -> Option<usize> {
    let items = vec![
        ("Русский".to_string(), current == 0),
        ("English".to_string(), current == 1),
    ];
    show_dropdown(owner, r, items, current)
}

fn pick_account(owner: HWND, r: RECT, current: usize, labels: &[String]) -> Option<usize> {
    let items: Vec<(String, bool)> = labels
        .iter()
        .enumerate()
        .map(|(i, l)| (l.clone(), i == current))
        .collect();
    show_dropdown(owner, r, items, current)
}

// ---------------------------------------------------------------------------
// Notifications and refresh
// ---------------------------------------------------------------------------

fn widget_tip_text() -> String {
    let ts = core().status.lock().unwrap().last_success;
    let updated = format_local_time(ts);
    if updated.is_empty() {
        tr("Обновлено —", "Updated —").to_string()
    } else if lang_en() {
        format!("Updated {}", updated)
    } else {
        format!("Обновлено {}", updated)
    }
}

fn show_tip() {
    let owner = widget_hwnd();
    if owner.is_null() {
        return;
    }
    let tw = px(206);
    let th = px(30);
    unsafe {
        let mut wr: RECT = zeroed();
        GetWindowRect(owner, &mut wr);
        let sw = GetSystemMetrics(SM_CXSCREEN);
        let sh = GetSystemMetrics(SM_CYSCREEN);
        let mut x = wr.left + ((wr.right - wr.left) - tw) / 2;
        let mut y = wr.top - th - px(8);
        if y < px(4) {
            y = wr.bottom + px(8);
        }
        x = x.clamp(px(4), (sw - tw - px(4)).max(px(4)));
        y = y.clamp(px(4), (sh - th - px(4)).max(px(4)));
        let tip = hwnd_from(TIP.load(Ordering::SeqCst));
        if tip.is_null() || IsWindow(tip) == 0 {
            let hinst = GetModuleHandleW(null());
            let cls = wide(CLASS_TIP);
            let title = wide(tr("MailDock — обновлено", "MailDock — Updated"));
            let h = CreateWindowExW(
                WS_EX_TOPMOST | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE | WS_EX_TRANSPARENT,
                cls.as_ptr(),
                title.as_ptr(),
                WS_POPUP,
                x,
                y,
                tw,
                th,
                null_mut(),
                null_mut(),
                hinst,
                null(),
            );
            if h.is_null() {
                return;
            }
            TIP.store(h as isize, Ordering::SeqCst);
            let rgn = CreateRoundRectRgn(0, 0, tw + 1, th + 1, px(16), px(16));
            if !rgn.is_null() {
                SetWindowRgn(h, rgn, 1);
            }
            ShowWindow(h, SW_SHOWNOACTIVATE);
            let _ = InvalidateRect(h, null(), 0);
        } else {
            SetWindowPos(tip, HWND_TOPMOST, x, y, tw, th, SWP_NOACTIVATE | SWP_SHOWWINDOW);
            let _ = InvalidateRect(tip, null(), 0);
        }
    }
}

fn hide_tip() {
    let tip = hwnd_from(TIP.load(Ordering::SeqCst));
    if !tip.is_null() && unsafe { IsWindow(tip) } != 0 {
        unsafe {
            let _ = ShowWindow(tip, SW_HIDE);
        }
    }
}

fn invalidate_tip() {
    let tip = hwnd_from(TIP.load(Ordering::SeqCst));
    if !tip.is_null() && unsafe { IsWindow(tip) } != 0 && unsafe { IsWindowVisible(tip) } != 0 {
        unsafe {
            let _ = InvalidateRect(tip, null(), 0);
        }
    }
}

fn paint_tip(hwnd: HWND) {
    let th = theme();
    let text = widget_tip_text();
    unsafe {
        let mut ps: PAINTSTRUCT = zeroed();
        let hdc = BeginPaint(hwnd, &mut ps);
        let mut rc: RECT = zeroed();
        GetClientRect(hwnd, &mut rc);
        let (w, h) = (rc.right, rc.bottom);
        let mem = CreateCompatibleDC(hdc);
        let bmp = CreateCompatibleBitmap(hdc, w, h);
        let old = SelectObject(mem, bmp as HGDIOBJ);
        fill_round_rect_grad(
            mem,
            RECT { left: 0, top: 0, right: w, bottom: h },
            px(8),
            th.card_top,
            th.card_bottom,
            th.border,
            1,
        );
        gdi_text(
            mem,
            &text,
            12,
            FW_NORMAL as i32,
            th.text,
            rc,
            DT_CENTER | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );
        let _ = BitBlt(hdc, 0, 0, w, h, mem, 0, 0, SRCCOPY);
        let _ = SelectObject(mem, old);
        let _ = DeleteObject(bmp as HGDIOBJ);
        let _ = DeleteDC(mem);
        let _ = EndPaint(hwnd, &ps);
    }
}

unsafe extern "system" fn tip_proc(hwnd: HWND, msg: u32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    match msg {
        WM_PAINT => {
            paint_tip(hwnd);
            0
        }
        WM_ERASEBKGND => 1,
        WM_NCHITTEST => HTTRANSPARENT as LRESULT,
        _ => DefWindowProcW(hwnd, msg, wparam, lparam),
    }
}

fn refresh_all() {
    invalidate_widget();
    invalidate_popup();
    refresh_tray();
    invalidate_tip();
    update_settings_status();
}

fn process_notify_queue() {
    if !core().cfg.lock().unwrap().notifications {
        NOTIFY_QUEUE.with(|q| q.borrow_mut().clear());
        return;
    }
    let item = NOTIFY_QUEUE.with(|q| q.borrow_mut().pop_front());
    let Some(m) = item else {
        return;
    };
    let title = if lang_en() {
        format!("New mail — {}", truncate_chars(&m.folder, 40))
    } else {
        format!("Новое письмо — {}", truncate_chars(&m.folder, 40))
    };
    let text = format!("{}: {}", truncate_chars(&m.from, 60), truncate_chars(&m.subject, 160));
    let ctrl = ctrl_hwnd();
    if !ctrl.is_null() {
        tray_balloon(ctrl, &title, &text, NIIF_INFO);
    }
}

fn on_mail() {
    let app = core();
    let enabled = app.cfg.lock().unwrap().notifications;
    {
        let mut rt = app.runtime.lock().unwrap();
        let drained: Vec<MailItem> = rt.pending_notify.drain(..).collect();
        if enabled {
            NOTIFY_QUEUE.with(|q| {
                let mut q = q.borrow_mut();
                for m in drained {
                    q.push_back(m);
                }
            });
        }
    }
    refresh_all();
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
        if show_now && !err.is_empty() && app.cfg.lock().unwrap().notifications {
            let ctrl = ctrl_hwnd();
            if !ctrl.is_null() {
                tray_balloon(ctrl, tr("MailDock — ошибка IMAP", "MailDock — IMAP error"), &truncate_chars(&err, 200), NIIF_WARNING);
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

unsafe fn apply_dwm_chrome(hwnd: HWND, th: &Theme) {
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
    let border: u32 = th.bg_top;
    let _ = DwmSetWindowAttribute(hwnd, 34, &border as *const u32 as *const c_void, 4);
    let caption: u32 = th.bg_top;
    let _ = DwmSetWindowAttribute(hwnd, 35, &caption as *const u32 as *const c_void, 4);
    let text: u32 = th.text;
    let _ = DwmSetWindowAttribute(hwnd, 36, &text as *const u32 as *const c_void, 4);
}

fn apply_dark(dark: bool) {
    let th = theme_for(dark);
    *THEME.get_or_init(|| Mutex::new(theme_for(dark))).lock().unwrap() = th;
    invalidate_widget();
    invalidate_popup();
    refresh_tray();
    let s = settings_hwnd();
    if !s.is_null() && unsafe { IsWindow(s) } != 0 {
        unsafe {
            apply_dwm_chrome(s, &th);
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

fn lang_pill_rect() -> RECT {
    lrect(600, 18, 156, 32)
}

fn theme_pill_rect() -> RECT {
    lrect(768, 18, 150, 32)
}

fn watchdog() {
    if MENU_OPEN.with(|c| c.get()) || !popup_hwnd().is_null() {
        update_settings_status();
        return;
    }
    let app = core();
    let cfg = app.cfg.lock().unwrap().clone();
    if cfg.show_widget {
        let mut widget = widget_hwnd();
        if widget.is_null() || unsafe { IsWindow(widget) } == 0 {
            create_widget();
            widget = widget_hwnd();
        }
        if !widget.is_null() {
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
                        }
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

fn field_rects() -> [(usize, RECT); 8] {
    [
        (ID_NAME, lrect(42, 172, 400, 34)),
        (ID_HOST, lrect(42, 230, 250, 34)),
        (ID_PORT, lrect(302, 230, 140, 34)),
        (ID_USER, lrect(42, 288, 400, 34)),
        (ID_PASS, lrect(42, 346, 400, 34)),
        (ID_URL, lrect(42, 404, 400, 34)),
        (ID_POLL, lrect(498, 524, 130, 34)),
        (ID_RECENT, lrect(498, 586, 120, 34)),
    ]
}

fn toggle_rects() -> [RECT; 2] {
    [lrect(42, 630, 38, 22), lrect(42, 664, 38, 22)]
}

fn toggle_hit_rects() -> [RECT; 2] {
    [lrect(42, 628, 400, 26), lrect(42, 662, 400, 26)]
}

fn anchor_rect() -> RECT {
    lrect(42, 524, 400, 34)
}

fn badge_color_rect() -> RECT {
    lrect(42, 582, 400, 34)
}

fn action_rect() -> RECT {
    lrect(638, 524, 260, 34)
}

fn mail_style_rect() -> RECT {
    lrect(628, 586, 270, 34)
}

fn notify_mode_rect() -> RECT {
    lrect(498, 650, 400, 34)
}

fn folder_scroll_rect() -> RECT {
    lrect(498, 434, 400, 4)
}

fn account_selector_rect() -> RECT {
    lrect(42, 118, 308, 30)
}

fn account_add_rect() -> RECT {
    lrect(358, 118, 38, 30)
}

fn account_del_rect() -> RECT {
    lrect(404, 118, 38, 30)
}

fn account_label(a: &Account) -> String {
    let n = a.name.trim();
    if !n.is_empty() {
        return n.to_string();
    }
    let u = a.imap_user.trim();
    if !u.is_empty() {
        return u.to_string();
    }
    let h = a.imap_host.trim();
    if !h.is_empty() {
        return h.to_string();
    }
    tr("новый аккаунт", "new account").to_string()
}

unsafe fn sync_edit_into_account(hwnd: HWND) {
    let name = get_text(GetDlgItem(hwnd, ID_NAME as i32)).trim().to_string();
    let host = get_text(GetDlgItem(hwnd, ID_HOST as i32)).trim().to_string();
    let port_s = get_text(GetDlgItem(hwnd, ID_PORT as i32)).trim().to_string();
    let user = get_text(GetDlgItem(hwnd, ID_USER as i32)).trim().to_string();
    let pass = get_text(GetDlgItem(hwnd, ID_PASS as i32));
    let url = get_text(GetDlgItem(hwnd, ID_URL as i32)).trim().to_string();
    let port = port_s.parse::<u16>().unwrap_or(0);
    SFORM.with(|f| {
        let mut f = f.borrow_mut();
        let i = f.account_idx.min(f.accounts.len().saturating_sub(1));
        if let Some(d) = f.accounts.get_mut(i) {
            d.account.name = name;
            d.account.imap_host = host;
            d.account.imap_port = port;
            d.account.imap_user = user;
            d.account.imap_password = pass;
            d.account.web_url = url;
        }
    });
}

fn stash_current_draft() {
    SFORM.with(|f| {
        let mut f = f.borrow_mut();
        let i = f.account_idx.min(f.accounts.len().saturating_sub(1));
        let folders = f.folders.clone();
        let checked = f.checked.clone();
        let loaded = f.folders_loaded;
        let page = f.folder_page;
        if let Some(d) = f.accounts.get_mut(i) {
            d.folders = folders;
            d.checked = checked;
            d.folders_loaded = loaded;
            d.folder_page = page;
        }
    });
}

unsafe fn load_account_fields(hwnd: HWND, idx: usize) {
    let draft = SFORM.with(|f| f.borrow().accounts.get(idx).cloned());
    let Some(d) = draft else {
        return;
    };
    let set = |id: usize, text: &str| {
        let h = GetDlgItem(hwnd, id as i32);
        if !h.is_null() {
            let w = wide(text);
            SendMessageW(h, WM_SETTEXT, 0, w.as_ptr() as LPARAM);
        }
    };
    set(ID_NAME, &d.account.name);
    set(ID_HOST, &d.account.imap_host);
    set(
        ID_PORT,
        &if d.account.imap_port == 0 { String::new() } else { d.account.imap_port.to_string() },
    );
    set(ID_USER, &d.account.imap_user);
    set(ID_PASS, &d.account.imap_password);
    set(ID_URL, &d.account.web_url);
    SFORM.with(|f| {
        let mut f = f.borrow_mut();
        f.account_idx = idx;
        f.folders = d.folders;
        f.checked = d.checked;
        f.folders_loaded = d.folders_loaded;
        f.folder_page = d.folder_page;
        f.folder_loading = false;
        f.folder_error = None;
    });
    redraw_fetch_button(hwnd);
}

unsafe fn switch_account(hwnd: HWND, idx: usize) {
    sync_edit_into_account(hwnd);
    stash_current_draft();
    FOLDER_FETCH_GEN.fetch_add(1, Ordering::SeqCst);
    *FOLDER_RESULT.get_or_init(|| Mutex::new(None)).lock().unwrap() = None;
    load_account_fields(hwnd, idx);
    let _ = InvalidateRect(hwnd, null(), 0);
}

fn folder_fetch_rect() -> RECT {
    lrect(758, 88, 140, 28)
}

const FOLDER_PAGE_SIZE: usize = 28;
const FOLDER_ROWS: usize = 14;

fn folder_list_rect() -> RECT {
    lrect(498, 140, 400, 286)
}

fn folder_hint_rect() -> RECT {
    lrect(498, 118, 160, 20)
}

fn folder_hint_text(form: &SForm) -> (String, bool) {
    let total = form.folders.len();
    let checked_count = form.checked.iter().filter(|b| **b).count();
    if form.folder_loading {
        (tr("Загрузка списка папок…", "Loading folders…").to_string(), false)
    } else if let Some(err) = &form.folder_error {
        (if lang_en() {
            format!("Error: {}", truncate_chars(err, 72))
        } else {
            format!("Ошибка: {}", truncate_chars(err, 72))
        }, true)
    } else if form.folders_loaded {
        if total == 0 {
            (tr("Папок не найдено", "No folders found").to_string(), false)
        } else if lang_en() {
            (format!("Selected {} of {}", checked_count, total), false)
        } else {
            (format!("Отмечено {} из {}", checked_count, total), false)
        }
    } else {
        (tr("Нажмите «Получить папки», чтобы загрузить список с сервера", "Click “Get folders” to load the list from the server").to_string(), false)
    }
}

fn folder_invert_rect(form: &SForm) -> RECT {
    let (hint, _) = folder_hint_text(form);
    let hw = unsafe { measure_text_width(&hint, 12, FW_NORMAL as i32) };
    let label = tr("Инвертировать выбор", "Invert selection");
    let bw = unsafe { measure_text_width(label, 10, FW_SEMIBOLD as i32) } + px(12);
    let left = px(498) + hw + px(8);
    let right = (left + bw).min(px(792));
    RECT { left, top: px(116), right, bottom: px(140) }
}

fn folder_page_text_rect() -> RECT {
    lrect(796, 118, 50, 20)
}

fn folder_pager_rects() -> [RECT; 2] {
    [lrect(850, 118, 22, 20), lrect(878, 118, 22, 20)]
}

fn settings_status_line(st: &mail::Status) -> String {
    match st.kind {
        STATUS_OK => {
            let base = if lang_en() {
                format!(
                    "Status: connected, {}, {}",
                    plural_en(st.accounts, "account", "accounts"),
                    plural_en(st.folders, "folder", "folders")
                )
            } else {
                format!(
                    "Статус: подключено, {}, {}",
                    plural_ru(st.accounts, "ящик", "ящика", "ящиков"),
                    plural_ru(st.folders, "папка", "папки", "папок")
                )
            };
            if st.folder_errors.is_empty() {
                format!("{base}.")
            } else if lang_en() {
                format!("{base}, errors: {}.", st.folder_errors.len())
            } else {
                format!("{base}, ошибок: {}.", st.folder_errors.len())
            }
        }
        STATUS_ERROR => {
            let e = truncate_chars(st.error.as_deref().unwrap_or(tr("ошибка", "error")), 80);
            if lang_en() {
                format!("Status: {e}")
            } else {
                format!("Статус: {e}")
            }
        }
        _ => tr("Статус: подключение…", "Status: connecting…").into(),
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
    form.folders.len().div_ceil(FOLDER_PAGE_SIZE).max(1)
}

unsafe fn read_conn(hwnd: HWND) -> Result<(String, u16, String, String), String> {
    let host = get_text(GetDlgItem(hwnd, ID_HOST as i32)).trim().to_string();
    let port_s = get_text(GetDlgItem(hwnd, ID_PORT as i32)).trim().to_string();
    let user = get_text(GetDlgItem(hwnd, ID_USER as i32)).trim().to_string();
    let pass = get_text(GetDlgItem(hwnd, ID_PASS as i32));
    if host.is_empty() {
        return Err(tr("Укажите IMAP-сервер.", "Specify IMAP server.").into());
    }
    if user.is_empty() {
        return Err(tr("Укажите логин.", "Specify login.").into());
    }
    if pass.is_empty() {
        return Err(tr("Укажите пароль (пароль приложения).", "Specify password (app password).").into());
    }
    let port = port_s
        .parse::<u16>()
        .ok()
        .filter(|p| *p > 0)
        .ok_or_else(|| tr("Порт должен быть числом от 1 до 65535.", "Port must be a number from 1 to 65535.").to_string())?;
    Ok((host, port, user, pass))
}

fn redraw_fetch_button(hwnd: HWND) {
    let btn = unsafe { GetDlgItem(hwnd, ID_FETCH as i32) };
    if !btn.is_null() {
        unsafe {
            let _ = InvalidateRect(btn, null(), 1);
            let _ = UpdateWindow(btn);
        }
    }
}

fn folder_fetch_start(hwnd: HWND) {
    unsafe {
        sync_edit_into_account(hwnd);
    }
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
    redraw_fetch_button(hwnd);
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
    let saved = SFORM.with(|f| {
        let f = f.borrow();
        f.accounts
            .get(f.account_idx)
            .and_then(|d| d.account.folders.clone())
    });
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
                        _ => match saved.as_ref().filter(|v| !v.is_empty()) {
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
    stash_current_draft();
    unsafe {
        let _ = InvalidateRect(s, null(), 0);
    }
    redraw_fetch_button(s);
}

unsafe fn draw_toggle(hdc: HDC, th: &Theme, tr: RECT, on: bool, label: &str, lrc: RECT) {
    let radius = (tr.bottom - tr.top) / 2;
    if on {
        fill_round_rect_grad(hdc, tr, radius, th.accent, th.accent2, th.accent2, 1);
    } else {
        let fill = if th.dark { th.hover } else { rgb(206, 213, 228) };
        fill_round_rect(hdc, tr, radius, fill, th.border, 1);
    }
    let d = tr.bottom - tr.top - px(4);
    let cx = if on { tr.right - px(2) - d / 2 } else { tr.left + px(2) + d / 2 };
    let cy = (tr.top + tr.bottom) / 2;
    let shadow = RECT {
        left: cx - d / 2,
        top: cy - d / 2 + px(1),
        right: cx + d / 2,
        bottom: cy + d / 2 + px(1),
    };
    fill_round_rect_alpha(hdc, shadow, d / 2, rgb(0, 0, 0), 70);
    let kr = RECT {
        left: cx - d / 2,
        top: cy - d / 2,
        right: cx + d / 2,
        bottom: cy + d / 2,
    };
    fill_round_rect(hdc, kr, d / 2, rgb(255, 255, 255), rgb(255, 255, 255), 1);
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

unsafe fn draw_github_icon(hdc: HDC, r: RECT, color: COLORREF) {
    if !GDI_PLUS_OK.load(Ordering::SeqCst) {
        return;
    }
    let mut g: *mut c_void = null_mut();
    if GdipCreateFromHDC(hdc, &mut g) != 0 || g.is_null() {
        return;
    }
    let _ = GdipSetSmoothingMode(g, 4);
    let w = (r.right - r.left) as f32;
    let h = (r.bottom - r.top) as f32;
    let pts: Vec<GpPointF> = GITHUB_POLY
        .iter()
        .map(|(x, y)| GpPointF { x: r.left as f32 + x * w, y: r.top as f32 + y * h })
        .collect();
    let mut brush: *mut c_void = null_mut();
    if GdipCreateSolidFill(argb_color_a(color, 255), &mut brush) == 0 && !brush.is_null() {
        let _ = GdipFillPolygon(g, brush, pts.as_ptr(), pts.len() as i32, 0);
        let _ = GdipDeleteBrush(brush);
    }
    let _ = GdipDeleteGraphics(g);
}

unsafe fn draw_checkbox(hdc: HDC, th: &Theme, x: i32, y: i32, size: i32, checked: bool) {
    let r = RECT { left: x, top: y, right: x + size, bottom: y + size };
    if checked {
        fill_round_rect_grad(hdc, r, px(4), th.accent, th.accent2, th.accent2, 1);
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

        fill_rect_grad(mem, rc, th.bg_top, th.bg_bottom);
        if form.scroll != 0 {
            let _ = SetViewportOrgEx(mem, 0, -form.scroll, null_mut());
        }

        // Header logo.
        let logo = lrect(24, 16, 30, 30);
        let shadow = RECT { left: logo.left, top: logo.top + px(3), right: logo.right, bottom: logo.bottom + px(3) };
        fill_round_rect_alpha(mem, shadow, px(10), rgb(0, 0, 0), if th.dark { 110 } else { 40 });
        fill_round_rect_grad(mem, logo, px(10), th.accent, th.accent2, th.accent2, 1);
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
            tr("Проверка IMAP-почты", "IMAP mail checker"),
            12,
            FW_NORMAL as i32,
            th.muted,
            lrect(64, 40, 220, 18),
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );

        // Language selector.
        let lp = lang_pill_rect();
        fill_round_rect_grad(mem, lp, px(16), th.card_top, th.card_bottom, th.border, 1);
        let lang_label = if form.lang_idx == 1 { "Language: English" } else { "Язык: Русский" };
        gdi_text(
            mem,
            lang_label,
            12,
            FW_NORMAL as i32,
            th.text,
            RECT {
                left: lp.left + px(12),
                top: lp.top,
                right: lp.right - px(26),
                bottom: lp.bottom,
            },
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );
        draw_chevron(mem, lp.right - px(16), (lp.top + lp.bottom) / 2, th.muted);

        // Theme selector.
        let tp = theme_pill_rect();
        fill_round_rect_grad(mem, tp, px(16), th.card_top, th.card_bottom, th.border, 1);
        let theme_label = match form.theme_idx {
            1 => tr("Тема: светлая", "Theme: light"),
            2 => tr("Тема: тёмная", "Theme: dark"),
            _ => tr("Тема: система", "Theme: system"),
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
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );
        draw_chevron(mem, tp.right - px(16), (tp.top + tp.bottom) / 2, th.muted);

        // Cards.
        for (rect, title) in [
            (lrect(22, 80, 440, 374), tr("IMAP-подключение", "IMAP connection")),
            (lrect(478, 80, 440, 374), tr("Папки для проверки", "Folders to check")),
            (lrect(478, 468, 440, 232), tr("Проверка и уведомления", "Checking & notifications")),
            (lrect(22, 468, 440, 232), tr("Виджет", "Widget")),
        ] {
            let sh = RECT { left: rect.left, top: rect.top + px(4), right: rect.right, bottom: rect.bottom + px(4) };
            fill_round_rect_alpha(mem, sh, px(16), rgb(0, 0, 0), if th.dark { 120 } else { 28 });
            fill_round_rect_grad(mem, rect, px(14), th.card_top, th.card_bottom, th.border, 1);
            let bar = RECT {
                left: rect.left + px(20),
                top: rect.top + px(15),
                right: rect.left + px(23),
                bottom: rect.top + px(31),
            };
            fill_round_rect_grad(mem, bar, px(2), th.accent, th.accent2, th.accent2, 1);
            gdi_text(
                mem,
                title,
                15,
                FW_SEMIBOLD as i32,
                th.text,
                RECT {
                    left: rect.left + px(30),
                    top: rect.top + px(12),
                    right: rect.right - px(20),
                    bottom: rect.top + px(34),
                },
                DT_LEFT | DT_VCENTER | DT_SINGLELINE,
            );
        }

        // Account selector in the IMAP card header.
        let accounts = &form.accounts;
        let aidx = form.account_idx.min(accounts.len().saturating_sub(1));
        let asel = account_selector_rect();
        fill_round_rect_grad(mem, asel, px(8), th.field, th.field, th.border, 1);
        let alabel = if let Some(d) = accounts.get(aidx) {
            format!("{}: {}", aidx + 1, account_label(&d.account))
        } else {
            tr("1: новый аккаунт", "1: new account").to_string()
        };
        gdi_text(
            mem,
            &alabel,
            12,
            FW_NORMAL as i32,
            th.text,
            RECT {
                left: asel.left + px(10),
                top: asel.top,
                right: asel.right - px(26),
                bottom: asel.bottom,
            },
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );
        draw_chevron(mem, asel.right - px(14), (asel.top + asel.bottom) / 2, th.muted);
        for (r, sym, enabled) in [
            (account_add_rect(), "+", true),
            (account_del_rect(), "−", accounts.len() > 1),
        ] {
            fill_round_rect(mem, r, px(8), th.field, th.border, 1);
            gdi_text(
                mem,
                sym,
                16,
                FW_SEMIBOLD as i32,
                if enabled { th.text } else { th.muted },
                r,
                DT_CENTER | DT_VCENTER | DT_SINGLELINE,
            );
        }

        // Folder card.
        let total = form.folders.len();
        let pages = folder_pages(&form);
        let page = form.folder_page.min(pages.saturating_sub(1));
        let (hint, is_err) = folder_hint_text(&form);
        let hint_color = if is_err { th.amber } else { th.muted };
        gdi_text(
            mem,
            &hint,
            12,
            FW_NORMAL as i32,
            hint_color,
            folder_hint_rect(),
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );
        if form.folders_loaded && total > 0 && !form.folder_loading && form.folder_error.is_none() {
            let r = folder_invert_rect(&form);
            fill_round_rect(mem, r, px(6), th.card_top, th.border, 1);
            gdi_text(
                mem,
                tr("Инвертировать выбор", "Invert selection"),
                10,
                FW_SEMIBOLD as i32,
                th.accent,
                r,
                DT_CENTER | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
            );
        }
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
        if pages > 1 && form.folders_loaded {
            let sc = folder_scroll_rect();
            let track_w = sc.right - sc.left;
            fill_round_rect(mem, sc, px(2), th.border, th.border, 1);
            let visible = total.min(FOLDER_PAGE_SIZE);
            let thumb_w = (track_w * visible as i32 / total.max(1) as i32).max(px(24)).min(track_w);
            let max_page = pages.saturating_sub(1).max(1) as i32;
            let thumb_x = sc.left + (track_w - thumb_w) * page as i32 / max_page;
            let thumb = RECT {
                left: thumb_x,
                top: sc.top,
                right: thumb_x + thumb_w,
                bottom: sc.bottom,
            };
            fill_round_rect_grad(mem, thumb, px(2), th.accent, th.accent2, th.accent2, 1);
        }
        if !form.folders_loaded {
            gdi_text(
                mem,
                tr("Список папок не загружен", "Folder list not loaded"),
                13,
                FW_NORMAL as i32,
                th.muted,
                lr,
                DT_CENTER | DT_VCENTER | DT_SINGLELINE,
            );
        } else if total == 0 {
            gdi_text(
                mem,
                tr("Папок не найдено", "No folders found"),
                13,
                FW_NORMAL as i32,
                th.muted,
                lr,
                DT_CENTER | DT_VCENTER | DT_SINGLELINE,
            );
        } else {
            let colw = (lr.right - lr.left - px(20) - px(12)) / 2;
            for row in 0..FOLDER_ROWS {
                for col in 0..2 {
                    let idx = page * FOLDER_PAGE_SIZE + row * 2 + col;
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
        let labels: [(usize, i32, i32, i32, &str); 9] = [
            (ID_NAME, 42, 150, 400, tr("Название (необязательно)", "Name (optional)")),
            (ID_HOST, 42, 208, 250, tr("IMAP-сервер", "IMAP server")),
            (ID_PORT, 302, 208, 140, tr("Порт", "Port")),
            (ID_USER, 42, 266, 400, tr("Логин (email)", "Login (email)")),
            (ID_PASS, 42, 324, 400, tr("Пароль (для Gmail, Яндекса и Mail.ru — пароль приложения)", "Password (app password for Gmail, Yandex, Mail.ru)")),
            (ID_URL, 42, 386, 400, tr("URL почтового ящика (кнопка Web и двойной клик)", "Mailbox URL (Web button & double-click)")),
            (ID_POLL, 498, 506, 130, tr("Интервал, сек", "Interval, sec")),
            (0, 638, 506, 260, tr("Действие при двойном клике", "Double-click action")),
            (ID_RECENT, 498, 568, 130, tr("Непрочитанных", "Unread shown")),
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
            if focused {
                let glow = RECT {
                    left: fr.left - px(2),
                    top: fr.top - px(2),
                    right: fr.right + px(2),
                    bottom: fr.bottom + px(2),
                };
                fill_round_rect_alpha(mem, glow, px(12), th.accent, if th.dark { 85 } else { 60 });
            }
            let border = if focused { th.accent } else { th.border };
            let bw = if focused { px(2) } else { 1 };
            fill_round_rect(mem, fr, px(10), th.field, border, bw);
        }

        // Click action selector.
        let ar = action_rect();
        fill_round_rect(mem, ar, px(10), th.field, th.border, 1);
        let action_label = click_action_label(form.click_idx);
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
        let anchor_label = ANCHORS.get(form.anchor_idx).map(|a| anchor_text(a.0)).unwrap_or("");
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
            tr("Положение виджета", "Widget position"),
            12,
            FW_NORMAL as i32,
            th.muted,
            lrect(42, 506, 400, 18),
            DT_LEFT | DT_VCENTER | DT_SINGLELINE,
        );
        gdi_text(
            mem,
            tr("Цвет кружка", "Badge color"),
            12,
            FW_NORMAL as i32,
            th.muted,
            lrect(42, 564, 400, 18),
            DT_LEFT | DT_VCENTER | DT_SINGLELINE,
        );

        // Widget badge color selector.
        let bc = badge_color_rect();
        fill_round_rect(mem, bc, px(10), th.field, th.border, 1);
        gdi_text(
            mem,
            badge_color_label(form.badge_idx),
            13,
            FW_NORMAL as i32,
            th.text,
            RECT {
                left: bc.left + px(12),
                top: bc.top,
                right: bc.right - px(32),
                bottom: bc.bottom,
            },
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );
        draw_chevron(mem, bc.right - px(20), (bc.top + bc.bottom) / 2, th.muted);

        // Toggles.
        let trs = toggle_rects();
        draw_toggle(
            mem,
            &th,
            trs[0],
            form.show,
            tr("Показывать виджет", "Show widget"),
            lrect(90, 628, 352, 24),
        );
        draw_toggle(
            mem,
            &th,
            trs[1],
            form.autostart,
            tr("Запуск при входе в Windows", "Start with Windows"),
            lrect(90, 662, 352, 24),
        );

        // Unread style selector.
        let mr = mail_style_rect();
        fill_round_rect(mem, mr, px(10), th.field, th.border, 1);
        let mail_label = mail_style_label(form.unread_idx);
        gdi_text(
            mem,
            mail_label,
            13,
            FW_NORMAL as i32,
            th.text,
            RECT {
                left: mr.left + px(12),
                top: mr.top,
                right: mr.right - px(32),
                bottom: mr.bottom,
            },
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );
        draw_chevron(mem, mr.right - px(20), (mr.top + mr.bottom) / 2, th.muted);
        gdi_text(
            mem,
            tr("Новые письма", "New mail"),
            12,
            FW_NORMAL as i32,
            th.muted,
            lrect(628, 568, 270, 18),
            DT_LEFT | DT_VCENTER | DT_SINGLELINE,
        );

        gdi_text(
            mem,
            tr("Уведомлять", "Notify"),
            12,
            FW_NORMAL as i32,
            th.muted,
            lrect(498, 632, 400, 18),
            DT_LEFT | DT_VCENTER | DT_SINGLELINE,
        );
        let nm = notify_mode_rect();
        fill_round_rect(mem, nm, px(10), th.field, th.border, 1);
        gdi_text(
            mem,
            notify_mode_label(form.notify_idx),
            13,
            FW_NORMAL as i32,
            th.text,
            RECT {
                left: nm.left + px(12),
                top: nm.top,
                right: nm.right - px(32),
                bottom: nm.bottom,
            },
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );
        draw_chevron(mem, nm.right - px(20), (nm.top + nm.bottom) / 2, th.muted);

        // Bottom status line.
        let line = settings_status_line(&st);
        gdi_text(
            mem,
            &line,
            12,
            FW_NORMAL as i32,
            th.muted,
            lrect(24, 706, 560, 24),
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );
        let ver = format!("MailDock v{}", APP_VERSION);
        let ver_w = measure_text_width(&ver, 11, FW_NORMAL as i32);
        let dot_w = measure_text_width("·", 11, FW_NORMAL as i32);
        gdi_text(
            mem,
            &ver,
            11,
            FW_NORMAL as i32,
            th.muted,
            RECT { left: px(24), top: px(732), right: px(24) + ver_w + px(2), bottom: px(750) },
            DT_LEFT | DT_VCENTER | DT_SINGLELINE,
        );
        let dot_x = px(24) + ver_w + px(10);
        gdi_text(
            mem,
            "·",
            11,
            FW_NORMAL as i32,
            th.muted,
            RECT { left: dot_x, top: px(732), right: dot_x + dot_w + px(2), bottom: px(750) },
            DT_LEFT | DT_VCENTER | DT_SINGLELINE,
        );
        draw_github_icon(mem, footer_icon_rect(), th.accent);

        let _ = SetViewportOrgEx(mem, 0, 0, null_mut());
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

unsafe extern "system" fn settings_collect_child(h: HWND, l: LPARAM) -> BOOL {
    let v = &mut *(l as *mut Vec<HWND>);
    v.push(h);
    1
}

fn settings_client_h(hwnd: HWND) -> i32 {
    let mut rc: RECT = unsafe { zeroed() };
    unsafe {
        GetClientRect(hwnd, &mut rc);
    }
    rc.bottom - rc.top
}

fn settings_max_scroll(hwnd: HWND) -> i32 {
    (px(SH) - settings_client_h(hwnd)).max(0)
}

unsafe fn settings_update_scrollbar(hwnd: HWND) {
    let content = px(SH);
    let page = settings_client_h(hwnd).max(1);
    let maxs = (content - page).max(0);
    let cur = SFORM.with(|f| f.borrow().scroll).clamp(0, maxs);
    let mut si: SCROLLINFO = zeroed();
    si.cbSize = size_of::<SCROLLINFO>() as u32;
    si.fMask = SIF_RANGE | SIF_PAGE | SIF_POS;
    si.nMin = 0;
    si.nMax = content.saturating_sub(1);
    si.nPage = page as u32;
    si.nPos = cur;
    SetScrollInfo(hwnd, SB_VERT, &si, 1);
}

unsafe fn settings_scroll_to(hwnd: HWND, target: i32) {
    let maxs = settings_max_scroll(hwnd);
    let new = target.clamp(0, maxs);
    let old = SFORM.with(|f| f.borrow().scroll);
    if new != old {
        SFORM.with(|f| f.borrow_mut().scroll = new);
        let delta = new - old;
        let mut kids: Vec<HWND> = Vec::new();
        EnumChildWindows(hwnd, Some(settings_collect_child), &mut kids as *mut Vec<HWND> as LPARAM);
        for k in kids {
            let mut r: RECT = zeroed();
            GetWindowRect(k, &mut r);
            let mut pt = POINT { x: r.left, y: r.top };
            let _ = ScreenToClient(hwnd, &mut pt);
            SetWindowPos(
                k,
                null_mut(),
                pt.x,
                pt.y - delta,
                0,
                0,
                SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE | SWP_NOCOPYBITS,
            );
        }
        let _ = RedrawWindow(
            hwnd,
            null(),
            null_mut(),
            RDW_INVALIDATE | RDW_ERASE | RDW_ALLCHILDREN | RDW_UPDATENOW,
        );
    }
    settings_update_scrollbar(hwnd);
}

unsafe fn settings_ensure_visible(hwnd: HWND, id: usize) {
    let ctrl = GetDlgItem(hwnd, id as i32);
    if ctrl.is_null() {
        return;
    }
    let mut r: RECT = zeroed();
    GetWindowRect(ctrl, &mut r);
    let mut pt = POINT { x: r.left, y: r.top };
    let _ = ScreenToClient(hwnd, &mut pt);
    let ch = settings_client_h(hwnd);
    let scroll = SFORM.with(|f| f.borrow().scroll);
    let top = pt.y;
    let bottom = pt.y + (r.bottom - r.top);
    let mut target = scroll;
    if top < px(6) {
        target = scroll + (top - px(6));
    } else if bottom > ch - px(6) {
        target = scroll + (bottom - (ch - px(6)));
    }
    if target != scroll {
        settings_scroll_to(hwnd, target);
    }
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
        let wa = work_area();
        let mut style = WS_CAPTION | WS_SYSMENU | WS_CLIPCHILDREN;
        let mut rc = RECT {
            left: 0,
            top: 0,
            right: px(SW),
            bottom: px(SH),
        };
        let _ = AdjustWindowRectEx(&mut rc, style, 0, 0);
        let max_h = (wa.bottom - wa.top).max(px(300));
        if rc.bottom - rc.top > max_h {
            style |= WS_VSCROLL;
            rc = RECT { left: 0, top: 0, right: px(SW), bottom: px(SH) };
            let _ = AdjustWindowRectEx(&mut rc, style, 0, 0);
        }
        let mut w = rc.right - rc.left;
        let mut h = rc.bottom - rc.top;
        let avail_w = (wa.right - wa.left).max(px(320));
        if w > avail_w {
            w = avail_w;
        }
        if h > max_h {
            h = max_h;
        }
        let x = wa.left + ((wa.right - wa.left) - w).max(0) / 2;
        let y = wa.top + ((wa.bottom - wa.top) - h).max(0) / 2;
        let cls = wide(CLASS_SETTINGS);
        let title = wide(tr("MailDock — настройки", "MailDock — Settings"));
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
        apply_dwm_chrome(hwnd, &th);

        let cfg = core().cfg.lock().unwrap().clone();
        set_lang_en(cfg.language == "en");
        let anchor_idx = ANCHORS
            .iter()
            .position(|(k, _)| *k == normalize_anchor(&cfg.anchor))
            .unwrap_or(3);
        let unread_idx = mail_style_index(&cfg.unread_style);
        let badge_idx = badge_color_index(&cfg.badge_color);
        let mut accounts: Vec<AccountDraft> = cfg
            .all_accounts()
            .into_iter()
            .map(|a| {
                let saved_folders: Vec<FolderEntry> = a
                    .folders
                    .clone()
                    .unwrap_or_default()
                    .into_iter()
                    .map(|name| FolderEntry { name, default_excluded: false })
                    .collect();
                let n = saved_folders.len();
                AccountDraft {
                    account: a,
                    folders: saved_folders,
                    checked: vec![true; n],
                    folders_loaded: n > 0,
                    folder_page: 0,
                }
            })
            .collect();
        if accounts.is_empty() {
            accounts.push(AccountDraft::default());
        }
        let a0 = accounts[0].account.clone();
        let click_idx = click_action_index(&cfg.click_action, &a0.web_url);
        let first_folders = accounts[0].folders.clone();
        let first_count = first_folders.len();
        SFORM.with(|f| {
            *f.borrow_mut() = SForm {
                show: cfg.show_widget,
                autostart: cfg.autostart,
                anchor_idx,
                focus: 0,
                theme_idx: theme_mode_index(&cfg.theme),
                lang_idx: if cfg.language == "en" { 1 } else { 0 },
                click_idx,
                unread_idx,
                badge_idx,
                notify_idx: if !cfg.notifications {
                    2
                } else {
                    notify_mode_index(&cfg.notify_mode)
                },
                accounts,
                account_idx: 0,
                scroll: 0,
                folders: first_folders,
                checked: vec![true; first_count],
                folders_loaded: first_count > 0,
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
        let values: [(usize, String, bool); 8] = [
            (ID_NAME, a0.name.clone(), false),
            (ID_HOST, a0.imap_host.clone(), false),
            (ID_PORT, if a0.imap_port == 0 { String::new() } else { a0.imap_port.to_string() }, false),
            (ID_USER, a0.imap_user.clone(), false),
            (ID_PASS, a0.imap_password.clone(), true),
            (ID_POLL, cfg.poll_seconds.to_string(), false),
            (ID_URL, a0.web_url.clone(), false),
            (ID_RECENT, cfg.recent_count.to_string(), false),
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
            (ID_CANCEL, tr("Отмена", "Cancel"), lrect(618, 712, 78, 36)),
            (ID_APPLY, tr("Применить", "Apply"), lrect(704, 712, 96, 36)),
            (ID_SAVE, tr("Сохранить", "Save"), lrect(808, 712, 110, 36)),
            (ID_FETCH, tr("Получить папки", "Get folders"), folder_fetch_rect()),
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
            if !btn.is_null() && !font.is_null() {
                SendMessageW(btn, WM_SETFONT, font as WPARAM, 1);
            }
        }

        ShowWindow(hwnd, SW_SHOW);
        let _ = SetForegroundWindow(hwnd);
        apply_dwm_chrome(hwnd, &th);
        settings_update_scrollbar(hwnd);
        // Focus the first empty field.
        for id in [ID_NAME, ID_HOST, ID_USER, ID_PASS] {
            let h = GetDlgItem(hwnd, id as i32);
            if !h.is_null() && get_text(h).is_empty() {
                let _ = SetFocus(h);
                break;
            }
        }
    }
}

fn settings_save(hwnd: HWND, close: bool) {
    let app = core();
    unsafe {
        sync_edit_into_account(hwnd);
        stash_current_draft();
        let poll_s = get_text(GetDlgItem(hwnd, ID_POLL as i32)).trim().to_string();
        let recent_s = get_text(GetDlgItem(hwnd, ID_RECENT as i32)).trim().to_string();
        let form = SFORM.with(|f| f.borrow().clone());
        let msg = |text: &str| {
            MessageBoxW(hwnd, wide(text).as_ptr(), wide("MailDock").as_ptr(), MB_OK | MB_ICONWARNING);
        };
        let Ok(poll) = poll_s.parse::<u64>() else {
            msg(tr("Интервал проверки должен быть числом от 5 до 3600.", "Check interval must be a number from 5 to 3600."));
            return;
        };
        if !(5..=3600).contains(&poll) {
            msg(tr("Интервал проверки должен быть от 5 до 3600 секунд.", "Check interval must be between 5 and 3600 seconds."));
            return;
        }
        let Ok(recent_count) = recent_s.parse::<usize>() else {
            msg(tr("Количество последних писем должно быть числом от 1 до 15.", "Unread count must be a number from 1 to 15."));
            return;
        };
        if !(1..=15).contains(&recent_count) {
            msg(tr("Количество последних писем должно быть от 1 до 15.", "Unread count must be between 1 and 15."));
            return;
        }
        let click_idx = form.click_idx.min(CLICK_ACTIONS.len() - 1);
        let click_action = CLICK_ACTIONS[click_idx].0.to_string();
        let unread_style = MAIL_STYLES[form.unread_idx.min(MAIL_STYLES.len() - 1)].0.to_string();
        let badge_color = BADGE_COLORS
            .get(form.badge_idx.min(BADGE_COLORS.len() - 1))
            .copied()
            .unwrap_or("auto")
            .to_string();
        let notify_mode = NOTIFY_MODES[form.notify_idx.min(NOTIFY_MODES.len() - 1)].0.to_string();
        let notifications = notify_mode != "off";
        let mut accounts_out: Vec<Account> = Vec::new();
        for (i, d) in form.accounts.iter().enumerate() {
            let n = i + 1;
            let name = d.account.name.trim().to_string();
            let host = d.account.imap_host.trim().to_string();
            let user = d.account.imap_user.trim().to_string();
            let pass = d.account.imap_password.clone();
            let web_url = d.account.web_url.trim().to_string();
            if name.is_empty() && host.is_empty() && user.is_empty() && pass.is_empty() && web_url.is_empty() {
                continue;
            }
            if host.is_empty() {
                msg(&if lang_en() {
                    format!("Account {n}: specify IMAP server.")
                } else {
                    format!("Аккаунт {n}: укажите IMAP-сервер.")
                });
                return;
            }
            if user.is_empty() {
                msg(&if lang_en() {
                    format!("Account {n}: specify login.")
                } else {
                    format!("Аккаунт {n}: укажите логин.")
                });
                return;
            }
            if pass.is_empty() {
                msg(&if lang_en() {
                    format!("Account {n}: specify password (app password).")
                } else {
                    format!("Аккаунт {n}: укажите пароль (пароль приложения).")
                });
                return;
            }
            let port = d.account.imap_port;
            if port == 0 {
                msg(&if lang_en() {
                    format!("Account {n}: port must be a number from 1 to 65535.")
                } else {
                    format!("Аккаунт {n}: порт должен быть числом от 1 до 65535.")
                });
                return;
            }
            if !web_url.is_empty() && !(web_url.starts_with("http://") || web_url.starts_with("https://")) {
                msg(&if lang_en() {
                    format!("Account {n}: URL must start with http:// or https://")
                } else {
                    format!("Аккаунт {n}: ссылка должна начинаться с http:// или https://")
                });
                return;
            }
            let folders = if d.folders_loaded {
                let chosen: Vec<String> = d
                    .folders
                    .iter()
                    .zip(d.checked.iter())
                    .filter(|(_, c)| **c)
                    .map(|(f, _)| f.name.clone())
                    .collect();
                if chosen.is_empty() {
                    msg(&if lang_en() {
                        format!("Account {n}: select at least one folder to check.")
                    } else {
                        format!("Аккаунт {n}: отметьте хотя бы одну папку для проверки.")
                    });
                    return;
                }
                Some(chosen)
            } else {
                d.account.folders.clone()
            };
            accounts_out.push(Account {
                name,
                imap_host: host,
                imap_port: port,
                imap_user: user,
                imap_password: pass,
                folders,
                web_url,
            });
        }
        if accounts_out.is_empty() {
            msg(tr("Укажите IMAP-сервер.", "Specify an IMAP server."));
            return;
        }
        if click_action == "site" && accounts_out.iter().all(|a| a.web_url.trim().is_empty()) {
            msg(tr(
                "Укажите URL хотя бы для одного почтового ящика или выберите другое действие при двойном клике.",
                "Specify a URL for at least one mailbox or choose another double-click action.",
            ));
            return;
        }
        let old = app.cfg.lock().unwrap().clone();
        let first = accounts_out.remove(0);
        let extra_accounts = accounts_out;
        let anchor = ANCHORS.get(form.anchor_idx).map(|a| a.0).unwrap_or("work-br").to_string();
        let theme_mode = match form.theme_idx {
            1 => "light",
            2 => "dark",
            _ => "auto",
        }
        .to_string();
        let language = if form.lang_idx == 1 { "en" } else { "ru" }.to_string();
        let new_cfg = Config {
            imap_name: first.name,
            imap_host: first.imap_host,
            imap_port: first.imap_port,
            imap_user: first.imap_user,
            imap_password: first.imap_password,
            poll_seconds: poll,
            recent_count,
            open_url: first.web_url,
            click_action,
            unread_style,
            badge_color,
            anchor: anchor.clone(),
            theme: theme_mode,
            language,
            show_widget: form.show,
            autostart: form.autostart,
            notifications,
            notify_mode,
            exclude_flags: old.exclude_flags.clone(),
            exclude_names: old.exclude_names.clone(),
            folders: first.folders,
            extra_accounts,
        };
        let old_ids: Vec<String> = old.all_accounts().iter().map(|a| a.key()).collect();
        let new_ids: Vec<String> = new_cfg.all_accounts().iter().map(|a| a.key()).collect();
        if old_ids != new_ids {
            let mut st = app.state.lock().unwrap();
            st.folders.clear();
            st.seen.clear();
            let _ = save_state(&app.state_path, &st);
        }
        if let Err(e) = save_config(&app.cfg_path, &new_cfg) {
            let text = if lang_en() {
                format!("Failed to save settings: {e}")
            } else {
                format!("Не удалось сохранить настройки: {e}")
            };
            msg(&text);
            return;
        }
        if old.autostart != new_cfg.autostart {
            apply_autostart(new_cfg.autostart);
        }
        *app.cfg.lock().unwrap() = new_cfg;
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
        if close {
            FOLDER_FETCH_GEN.fetch_add(1, Ordering::SeqCst);
            let _ = DestroyWindow(hwnd);
        } else {
            update_settings_status();
            let _ = RedrawWindow(
                hwnd,
                null(),
                null_mut(),
                RDW_INVALIDATE | RDW_ERASE | RDW_ALLCHILDREN | RDW_UPDATENOW,
            );
        }
    }
}

fn popup_hwnd() -> HWND {
    hwnd_from(POPUP.load(Ordering::SeqCst))
}

fn popup_refresh_rect(w: i32) -> RECT {
    RECT { left: w - px(16) - px(28), top: px(10), right: w - px(16), bottom: px(38) }
}

fn popup_rows(want: usize, have: usize) -> usize {
    let sh = unsafe { GetSystemMetrics(SM_CYSCREEN) };
    let max_rows = ((sh - px(90)) / px(POPUP_ROW_H)).clamp(1, 15) as usize;
    have.min(want).min(max_rows).max(1)
}

fn popup_height_count(count: usize) -> i32 {
    if count == 0 {
        px(54) + px(40) + px(10)
    } else {
        px(54) + count as i32 * px(POPUP_ROW_H) + px(10)
    }
}

fn popup_confirm_rects(w: i32, y: i32) -> (RECT, RECT) {
    let top = y + px(4);
    let bottom = y + px(52);
    let right = w - px(8);
    let cancel = RECT { left: right - px(70), top, right, bottom };
    let confirm = RECT { left: cancel.left - px(4) - px(94), top, right: cancel.left - px(4), bottom };
    (confirm, cancel)
}

fn popup_row_action_rects(w: i32, y: i32, show_web: bool) -> (Option<RECT>, RECT, RECT) {
    let top = y + px(4);
    let bottom = y + px(52);
    let right = w - px(8);
    let delete = RECT { left: right - px(72), top, right, bottom };
    let read = RECT { left: delete.left - px(4) - px(90), top, right: delete.left - px(4), bottom };
    let web = if show_web {
        Some(RECT { left: read.left - px(4) - px(60), top, right: read.left - px(4), bottom })
    } else {
        None
    };
    (web, read, delete)
}

fn start_mail_action(hwnd: HWND, idx: usize, mark: bool) {
    let app = core();
    let item = { app.runtime.lock().unwrap().latest.get(idx).cloned() };
    let Some(item) = item else {
        return;
    };
    let cfg = app.cfg.lock().unwrap().clone();
    let mut acc_cfg = cfg.clone();
    if let Some(a) = cfg.all_accounts().into_iter().find(|a| a.key() == item.account_key) {
        acc_cfg.imap_host = a.imap_host;
        acc_cfg.imap_port = a.imap_port;
        acc_cfg.imap_user = a.imap_user;
        acc_cfg.imap_password = a.imap_password;
        acc_cfg.folders = a.folders;
        acc_cfg.open_url = a.web_url;
    }
    let ctrl = app.ctrl_hwnd.load(Ordering::SeqCst);
    POPUP_REMOVING.with(|c| c.set(idx as i32));
    POPUP_REMOVE_T.with(|c| c.set(0.0));
    POPUP_REMOVE_LAST.with(|c| c.set(None));
    POPUP_REMOVE_KEY.with(|c| *c.borrow_mut() = Some((item.account_key.clone(), item.raw_folder.clone(), item.uid)));
    POPUP_CONFIRM.with(|c| c.set(-1));
    POPUP_CONFIRM_T.with(|c| c.set(0.0));
    POPUP_CONFIRM_LAST.with(|c| c.set(None));
    POPUP_CONFIRM_CLOSING.with(|c| c.set(false));
    POPUP_SELECTED.with(|c| c.set(-1));
    POPUP_SLIDE.with(|c| c.set(0.0));
    POPUP_OPEN.with(|c| c.set(false));
    POPUP_HOVER.with(|c| c.set(-1));
    POPUP_ANIM_LAST.with(|c| c.set(None));
    let _ = unsafe { InvalidateRect(hwnd, null(), 0) };
    thread::spawn(move || {
        let res = if mark {
            mark_read(&acc_cfg, &item.raw_folder, item.uid)
        } else {
            delete_message(&acc_cfg, &item.raw_folder, item.uid)
        };
        *ACTION_RESULT.get_or_init(|| Mutex::new(None)).lock().unwrap() = Some(res);
        let h = hwnd_from(ctrl);
        if !h.is_null() {
            unsafe {
                PostMessageW(h, WM_APP_ACTION, 0, 0);
            }
        }
    });
}

fn on_action_result() {
    let taken = ACTION_RESULT.get_or_init(|| Mutex::new(None)).lock().unwrap().take();
    if let Some(Err(e)) = taken {
        if core().cfg.lock().unwrap().notifications {
            let ctrl = ctrl_hwnd();
            if !ctrl.is_null() {
                tray_balloon(ctrl, tr("MailDock — ошибка", "MailDock — error"), &truncate_chars(&e, 200), NIIF_WARNING);
            }
        }
    }
    restart_worker(core());
}

fn invalidate_popup() {
    let p = popup_hwnd();
    if p.is_null() || unsafe { IsWindow(p) } == 0 {
        return;
    }
    if POPUP_REMOVING.with(|c| c.get()) >= 0 {
        unsafe {
            let _ = InvalidateRect(p, null(), 0);
        }
        return;
    }
    let app = core();
    let want = app.cfg.lock().unwrap().recent_count.clamp(1, 15);
    let have = app.runtime.lock().unwrap().latest.len();
    let rows = popup_rows(want, have);
    let count = have.min(want).min(rows);
    let h = popup_height_count(count);
    unsafe {
        let mut r: RECT = zeroed();
        GetWindowRect(p, &mut r);
        let w = r.right - r.left;
        if r.bottom - r.top != h {
            let bottom = r.bottom;
            SetWindowPos(
                p,
                null_mut(),
                r.left,
                bottom - h,
                w,
                h,
                SWP_NOACTIVATE | SWP_NOZORDER,
            );
            let rgn = CreateRoundRectRgn(0, 0, w + 1, h + 1, px(28), px(28));
            if !rgn.is_null() {
                SetWindowRgn(p, rgn, 1);
            }
        }
        let _ = InvalidateRect(p, null(), 0);
    }
}

fn close_popup() {
    let p = popup_hwnd();
    POPUP.store(0, Ordering::SeqCst);
    if !p.is_null() && unsafe { IsWindow(p) } != 0 {
        unsafe {
            let _ = DestroyWindow(p);
        }
    }
}

fn close_popup_animated(hwnd: HWND) {
    if POPUP_CLOSING.with(|c| c.replace(true)) {
        return;
    }
    POPUP_VIS_LAST.with(|c| c.set(None));
    POPUP_HOVER.with(|c| c.set(-1));
    let _ = unsafe { InvalidateRect(hwnd, null(), 0) };
}

fn show_mail_popup(from_widget: bool) {
    close_popup();
    let app = core();
    let want = app.cfg.lock().unwrap().recent_count.clamp(1, 15);
    let have = app.runtime.lock().unwrap().latest.len();
    let rows = popup_rows(want, have);
    let count = have.min(want).min(rows);
    let w = px(460);
    let h = popup_height_count(count);
    POPUP_SELECTED.with(|c| c.set(-1));
    POPUP_SLIDE.with(|c| c.set(0.0));
    POPUP_OPEN.with(|c| c.set(false));
    POPUP_ANIM_LAST.with(|c| c.set(None));
    POPUP_REMOVING.with(|c| c.set(-1));
    POPUP_REMOVE_T.with(|c| c.set(0.0));
    POPUP_REMOVE_LAST.with(|c| c.set(None));
    POPUP_REMOVE_KEY.with(|c| *c.borrow_mut() = None);
    POPUP_CONFIRM.with(|c| c.set(-1));
    POPUP_CONFIRM_T.with(|c| c.set(0.0));
    POPUP_CONFIRM_LAST.with(|c| c.set(None));
    POPUP_CONFIRM_CLOSING.with(|c| c.set(false));
    let sw = unsafe { GetSystemMetrics(SM_CXSCREEN) };
    let sh = unsafe { GetSystemMetrics(SM_CYSCREEN) };
    let gap = px(8);
    let (ax, ay, aw, ah) = if from_widget {
        let wd = widget_hwnd();
        if wd.is_null() {
            return;
        }
        let mut r: RECT = unsafe { zeroed() };
        unsafe {
            GetWindowRect(wd, &mut r);
        }
        (r.left, r.top, r.right - r.left, r.bottom - r.top)
    } else {
        let mut pt: POINT = unsafe { zeroed() };
        unsafe {
            GetCursorPos(&mut pt);
        }
        (pt.x, pt.y, 0, 0)
    };
    let mut x = if from_widget { ax + (aw - w) / 2 } else { ax - w / 2 };
    let mut y = if from_widget { ay - h - gap } else { ay - h - px(10) };
    if y < px(4) {
        y = if from_widget { ay + ah + gap } else { ay + px(10) };
    }
    x = x.clamp(px(4), (sw - w - px(4)).max(px(4)));
    y = y.clamp(px(4), (sh - h - px(4)).max(px(4)));
    POPUP_BASE_Y.with(|c| c.set(y));
    POPUP_VIS_T.with(|c| c.set(0.0));
    POPUP_VIS_LAST.with(|c| c.set(None));
    POPUP_CLOSING.with(|c| c.set(false));
    let start_y = (y + px(12)).min(sh - h - px(4));
    unsafe {
        let hinst = GetModuleHandleW(null());
        let cls = wide(CLASS_POPUP);
        let title = wide(tr("MailDock — новые письма", "MailDock — New mail"));
        let hwnd = CreateWindowExW(
            WS_EX_TOPMOST | WS_EX_TOOLWINDOW | WS_EX_LAYERED,
            cls.as_ptr(),
            title.as_ptr(),
            WS_POPUP,
            x,
            start_y,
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
        POPUP.store(hwnd as isize, Ordering::SeqCst);
        let _ = SetLayeredWindowAttributes(hwnd, 0, 0, LWA_ALPHA);
        let rgn = CreateRoundRectRgn(0, 0, w + 1, h + 1, px(28), px(28));
        if !rgn.is_null() {
            SetWindowRgn(hwnd, rgn, 1);
        }
        let corner = DWMWCP_ROUND;
        let _ = DwmSetWindowAttribute(
            hwnd,
            DWMWA_WINDOW_CORNER_PREFERENCE as u32,
            &corner as *const i32 as *const c_void,
            4,
        );
        ShowWindow(hwnd, SW_SHOWNOACTIVATE);
        SetTimer(hwnd, 2, 25, None);
        POPUP_HOVER.with(|c| c.set(-1));
        POPUP_SPIN.with(|c| c.set(0.0));
        POPUP_REFRESHING.with(|c| c.set(false));
        POPUP_ANIM_LAST.with(|c| c.set(None));
        SetTimer(hwnd, 3, 12, None);
    }
}

fn civil_from_days(z: i64) -> (i64, u32, u32) {
    let z = z + 719468;
    let era = if z >= 0 { z } else { z - 146096 } / 146097;
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = mp + if mp < 10 { 3 } else { -9 };
    (y + if m <= 2 { 1 } else { 0 }, m as u32, d as u32)
}

fn format_local_time(ts: i64) -> String {
    if ts <= 0 {
        return String::new();
    }
    let days = ts.div_euclid(86400);
    let secs = ts.rem_euclid(86400);
    let (y, m, d) = civil_from_days(days);
    let utc = SYSTEMTIME {
        wYear: y as u16,
        wMonth: m as u16,
        wDayOfWeek: 0,
        wDay: d as u16,
        wHour: (secs / 3600) as u16,
        wMinute: ((secs % 3600) / 60) as u16,
        wSecond: (secs % 60) as u16,
        wMilliseconds: 0,
    };
    let mut local: SYSTEMTIME = unsafe { zeroed() };
    let ok = unsafe { SystemTimeToTzSpecificLocalTime(null(), &utc, &mut local) };
    if ok != 0 {
        format!(
            "{:02}.{:02}.{:04} {:02}:{:02}",
            local.wDay, local.wMonth, local.wYear, local.wHour, local.wMinute
        )
    } else {
        format!("{:02}.{:02}.{:04} {:02}:{:02}", d, m, y, utc.wHour, utc.wMinute)
    }
}

unsafe fn draw_check_icon(hdc: HDC, cx: i32, cy: i32, r: i32, color: COLORREF) {
    let pen = CreatePen(PS_SOLID, (px(2) - 1).max(2), color);
    let op = SelectObject(hdc, pen as HGDIOBJ);
    let ob = SelectObject(hdc, GetStockObject(HOLLOW_BRUSH));
    let _ = Ellipse(hdc, cx - r, cy - r, cx + r, cy + r);
    let _ = MoveToEx(hdc, cx - r * 45 / 100, cy + r * 2 / 100, null_mut());
    let _ = LineTo(hdc, cx - r * 8 / 100, cy + r * 38 / 100);
    let _ = LineTo(hdc, cx + r * 52 / 100, cy - r * 36 / 100);
    SelectObject(hdc, op);
    SelectObject(hdc, ob);
    let _ = DeleteObject(pen as HGDIOBJ);
}

unsafe fn draw_trash_icon(hdc: HDC, cx: i32, cy: i32, color: COLORREF) {
    let pen = CreatePen(PS_SOLID, (px(2) - 1).max(2), color);
    let op = SelectObject(hdc, pen as HGDIOBJ);
    let _ = MoveToEx(hdc, cx - px(5), cy - px(4), null_mut());
    let _ = LineTo(hdc, cx + px(5), cy - px(4));
    let _ = MoveToEx(hdc, cx - px(2), cy - px(4), null_mut());
    let _ = LineTo(hdc, cx - px(2), cy - px(6));
    let _ = LineTo(hdc, cx + px(2), cy - px(6));
    let _ = LineTo(hdc, cx + px(2), cy - px(4));
    let _ = MoveToEx(hdc, cx - px(4), cy - px(2), null_mut());
    let _ = LineTo(hdc, cx - px(3), cy + px(6));
    let _ = LineTo(hdc, cx + px(3), cy + px(6));
    let _ = LineTo(hdc, cx + px(4), cy - px(2));
    let _ = MoveToEx(hdc, cx - px(1), cy, null_mut());
    let _ = LineTo(hdc, cx - px(1), cy + px(4));
    let _ = MoveToEx(hdc, cx + px(1), cy, null_mut());
    let _ = LineTo(hdc, cx + px(1), cy + px(4));
    SelectObject(hdc, op);
    let _ = DeleteObject(pen as HGDIOBJ);
}

unsafe fn draw_globe_icon(hdc: HDC, cx: i32, cy: i32, r: i32, color: COLORREF) {
    let pen = CreatePen(PS_SOLID, (px(2) - 1).max(2), color);
    let op = SelectObject(hdc, pen as HGDIOBJ);
    let ob = SelectObject(hdc, GetStockObject(HOLLOW_BRUSH));
    let _ = Ellipse(hdc, cx - r, cy - r, cx + r, cy + r);
    let _ = MoveToEx(hdc, cx - r, cy, null_mut());
    let _ = LineTo(hdc, cx + r, cy);
    let _ = Ellipse(hdc, cx - r / 2, cy - r, cx + r / 2, cy + r);
    SelectObject(hdc, op);
    SelectObject(hdc, ob);
    let _ = DeleteObject(pen as HGDIOBJ);
}

fn paint_popup(hwnd: HWND) {
    let th = theme();
    let st = core().status.lock().unwrap().clone();
    let want = core().cfg.lock().unwrap().recent_count.clamp(1, 15);
    let multi = core().cfg.lock().unwrap().all_accounts().len() > 1;
    let latest = core().runtime.lock().unwrap().latest.clone();
    let hover_item = POPUP_HOVER.with(|c| c.get());
    unsafe {
        let mut ps: PAINTSTRUCT = zeroed();
        let hdc = BeginPaint(hwnd, &mut ps);
        let mut rc: RECT = zeroed();
        GetClientRect(hwnd, &mut rc);
        let (w, h) = (rc.right, rc.bottom);
        let mem = CreateCompatibleDC(hdc);
        let bmp = CreateCompatibleBitmap(hdc, w, h);
        let old = SelectObject(mem, bmp as HGDIOBJ);

        fill_round_rect_grad(mem, RECT { left: 0, top: 0, right: w, bottom: h }, px(14), th.card_top, th.card_bottom, th.border, 1);
        let pad = px(16);
        let tile = RECT { left: pad, top: px(12), right: pad + px(28), bottom: px(40) };
        fill_round_rect_grad(mem, tile, px(8), th.accent, th.accent2, th.accent2, 1);
        draw_envelope_glyph(
            mem,
            RECT { left: tile.left + px(6), top: tile.top + px(8), right: tile.right - px(6), bottom: tile.bottom - px(8) },
            rgb(255, 255, 255),
            (px(2) - 1).max(1),
        );
        gdi_text(
            mem,
            tr("Новые письма", "New mail"),
            15,
            FW_SEMIBOLD as i32,
            th.text,
            RECT { left: pad + px(38), top: px(5), right: w - pad - px(34), bottom: px(25) },
            DT_LEFT | DT_VCENTER | DT_SINGLELINE,
        );
        let updated = format_local_time(st.last_success);
        let updated_text = if updated.is_empty() {
            tr("Обновлено —", "Updated —").to_string()
        } else if lang_en() {
            format!("Updated {}", updated)
        } else {
            format!("Обновлено {}", updated)
        };
        gdi_text(
            mem,
            &updated_text,
            11,
            FW_NORMAL as i32,
            th.muted,
            RECT { left: pad + px(38), top: px(24), right: w - pad - px(34), bottom: px(43) },
            DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
        );
        let rr = popup_refresh_rect(w);
        let rhover = hover_item == -2;
        let refreshing = POPUP_REFRESHING.with(|c| c.get()) || st.kind == STATUS_CONNECTING;
        let active = rhover || refreshing;
        paint_round_rect(
            mem,
            rr,
            (rr.bottom - rr.top) / 2,
            th.accent,
            th.accent,
            th.accent,
            1,
            if active { 82 } else { 34 },
            if active { 210 } else { 92 },
        );
        draw_refresh_glyph(
            mem,
            (rr.left + rr.right) / 2,
            (rr.top + rr.bottom) / 2,
            px(6),
            th.accent,
            th.accent2,
            (px(2) - 1).max(2),
            POPUP_SPIN.with(|c| c.get()),
        );
        let pen = CreatePen(PS_SOLID, 1, th.border);
        let op = SelectObject(mem, pen as HGDIOBJ);
        let _ = MoveToEx(mem, pad, px(52), null_mut());
        let _ = LineTo(mem, w - pad, px(52));
        SelectObject(mem, op);
        let _ = DeleteObject(pen as HGDIOBJ);

        let rows = popup_rows(want, latest.len());
        let count = latest.len().min(want).min(rows);
        let selected = POPUP_SELECTED.with(|c| c.get());
        let slide = POPUP_SLIDE.with(|c| c.get());
        if count == 0 {
            let msg = if st.kind == STATUS_CONNECTING {
                tr("Проверка почты…", "Checking mail…")
            } else {
                tr("Новых писем нет", "No new mail")
            };
            gdi_text(
                mem,
                msg,
                13,
                FW_NORMAL as i32,
                th.muted,
                RECT { left: pad, top: px(54), right: w - pad, bottom: h - px(10) },
                DT_CENTER | DT_VCENTER | DT_SINGLELINE,
            );
        } else {
            let row_h = px(POPUP_ROW_H);
            let mut y = px(54);
            let danger_top = if th.dark { rgb(239, 83, 80) } else { rgb(224, 62, 62) };
            let danger_bottom = if th.dark { rgb(196, 48, 48) } else { rgb(186, 42, 42) };
            let web_top = if th.dark { rgb(56, 189, 248) } else { rgb(14, 165, 233) };
            let web_bottom = if th.dark { rgb(37, 99, 235) } else { rgb(2, 132, 199) };
            let removing = POPUP_REMOVING.with(|c| c.get());
            let rem_t = POPUP_REMOVE_T.with(|c| c.get());
            let rem_e = {
                let t = rem_t.clamp(0.0, 1.0);
                t * t * (3.0 - 2.0 * t)
            };
            for i in 0..count {
                let m = &latest[i];
                let is_removing = removing == i as i32;
                let cur_h = if is_removing {
                    (row_h as f32 * (1.0 - rem_e)) as i32
                } else {
                    row_h
                };
                if cur_h <= 0 {
                    continue;
                }
                let row_saved = SaveDC(mem);
                let _ = IntersectClipRect(mem, 0, y, w, y + cur_h);
                let is_selected = selected == i as i32;
                let is_hover = hover_item == 200 + i as i32;
                let show_web = !m.web_url.trim().is_empty();
                if !is_selected && is_hover {
                    fill_round_rect(
                        mem,
                        RECT { left: px(8), top: y + px(2), right: w - px(8), bottom: y + row_h - px(2) },
                        px(10),
                        th.hover,
                        th.hover,
                        1,
                    );
                }
                let mut off = 0i32;
                if is_selected {
                    let t = slide.clamp(0.0, 1.0);
                    let eased = t * t * (3.0 - 2.0 * t);
                    let reveal = if show_web { px(POPUP_REVEAL) } else { px(176) };
                    off = (reveal as f32 * eased) as i32;
                    if off > 0 {
                        let saved = SaveDC(mem);
                        let _ = IntersectClipRect(mem, w - off, y, w, y + row_h);
                        let draw_actions = |yy: i32| {
                            let (web_r, read_r, del_r) = popup_row_action_rects(w, yy, show_web);
                            if let Some(wr) = web_r {
                                let wh = hover_item == 99;
                                fill_round_rect_grad(mem, wr, px(10), web_top, web_bottom, web_bottom, 1);
                                if wh {
                                    fill_round_rect_alpha(mem, wr, px(10), rgb(255, 255, 255), 32);
                                }
                                let wcx = (wr.left + wr.right) / 2;
                                draw_globe_icon(mem, wcx, wr.top + px(18), px(6), rgb(255, 255, 255));
                                gdi_text(
                                    mem,
                                    "Web",
                                    10,
                                    FW_SEMIBOLD as i32,
                                    rgb(255, 255, 255),
                                    RECT { left: wr.left, top: wr.top + px(27), right: wr.right, bottom: wr.bottom - px(3) },
                                    DT_CENTER | DT_VCENTER | DT_SINGLELINE,
                                );
                            }
                            let read_hover = hover_item == 100;
                            let del_hover = hover_item == 101;
                            fill_round_rect_grad(mem, read_r, px(10), th.accent, th.accent2, th.accent2, 1);
                            if read_hover {
                                fill_round_rect_alpha(mem, read_r, px(10), rgb(255, 255, 255), 34);
                            }
                            let rcx = (read_r.left + read_r.right) / 2;
                            draw_check_icon(mem, rcx, read_r.top + px(18), px(6), rgb(255, 255, 255));
                            gdi_text(
                                mem,
                                tr("Прочитано", "Read"),
                                10,
                                FW_SEMIBOLD as i32,
                                rgb(255, 255, 255),
                                RECT { left: read_r.left, top: read_r.top + px(27), right: read_r.right, bottom: read_r.bottom - px(3) },
                                DT_CENTER | DT_VCENTER | DT_SINGLELINE,
                            );
                            fill_round_rect_grad(mem, del_r, px(10), danger_top, danger_bottom, danger_bottom, 1);
                            if del_hover {
                                fill_round_rect_alpha(mem, del_r, px(10), rgb(255, 255, 255), 30);
                            }
                            let dcx = (del_r.left + del_r.right) / 2;
                            draw_trash_icon(mem, dcx, del_r.top + px(19), rgb(255, 255, 255));
                            gdi_text(
                                mem,
                                tr("Удалить", "Delete"),
                                10,
                                FW_SEMIBOLD as i32,
                                rgb(255, 255, 255),
                                RECT { left: del_r.left, top: del_r.top + px(27), right: del_r.right, bottom: del_r.bottom - px(3) },
                                DT_CENTER | DT_VCENTER | DT_SINGLELINE,
                            );
                        };
                        let confirm_active = POPUP_CONFIRM.with(|c| c.get()) == i as i32;
                        if confirm_active {
                            let ct = POPUP_CONFIRM_T.with(|c| c.get()).clamp(0.0, 1.0);
                            let ce = ct * ct * (3.0 - 2.0 * ct);
                            if ce < 1.0 {
                                let up = (ce * row_h as f32) as i32;
                                draw_actions(y - up);
                            }
                            if ce > 0.0 {
                                let down = ((1.0 - ce) * row_h as f32) as i32;
                                let (confirm_r, cancel_r) = popup_confirm_rects(w, y + down);
                                let cf_hover = hover_item == 102;
                                let cn_hover = hover_item == 103;
                                fill_round_rect_grad(mem, confirm_r, px(10), danger_top, danger_bottom, danger_bottom, 1);
                                if cf_hover {
                                    fill_round_rect_alpha(mem, confirm_r, px(10), rgb(255, 255, 255), 30);
                                }
                                gdi_text(
                                    mem,
                                    tr("Подтвердить", "Confirm"),
                                    10,
                                    FW_SEMIBOLD as i32,
                                    rgb(255, 255, 255),
                                    confirm_r,
                                    DT_CENTER | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
                                );
                                fill_round_rect_grad(mem, cancel_r, px(10), th.card_top, th.card_bottom, th.border, 1);
                                if cn_hover {
                                    fill_round_rect_alpha(
                                        mem,
                                        cancel_r,
                                        px(10),
                                        if th.dark { rgb(255, 255, 255) } else { rgb(0, 0, 0) },
                                        if th.dark { 22 } else { 14 },
                                    );
                                }
                                gdi_text(
                                    mem,
                                    tr("Отмена", "Cancel"),
                                    10,
                                    FW_SEMIBOLD as i32,
                                    th.text,
                                    cancel_r,
                                    DT_CENTER | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
                                );
                            }
                        } else {
                            draw_actions(y);
                        }
                        let _ = RestoreDC(mem, saved);
                    }
                }
                let saved = SaveDC(mem);
                let _ = IntersectClipRect(mem, 0, y, (w - off).max(0), y + row_h);
                let av = px(32);
                let ax = pad - off;
                let ay = y + px(12);
                let hash: u32 = m.from.bytes().fold(0u32, |a, b| a.wrapping_add(b as u32));
                let palette = [th.accent, th.accent2, th.green, th.amber, rgb(94, 140, 255), rgb(236, 110, 160)];
                let ac = palette[(hash as usize) % palette.len()];
                fill_round_rect_grad(
                    mem,
                    RECT { left: ax, top: ay, right: ax + av, bottom: ay + av },
                    av / 2,
                    ac,
                    ac,
                    ac,
                    1,
                );
                let initial: String = m
                    .from
                    .chars()
                    .find(|c| c.is_alphanumeric())
                    .map(|c| c.to_uppercase().collect())
                    .unwrap_or_else(|| "?".to_string());
                gdi_text(
                    mem,
                    &initial,
                    13,
                    FW_SEMIBOLD as i32,
                    rgb(255, 255, 255),
                    RECT { left: ax, top: ay, right: ax + av, bottom: ay + av },
                    DT_CENTER | DT_VCENTER | DT_SINGLELINE,
                );
                let text_left = pad + px(44) - off;
                gdi_text(
                    mem,
                    &m.from,
                    13,
                    FW_SEMIBOLD as i32,
                    th.text,
                    RECT { left: text_left, top: y + px(7), right: w - pad - px(118) - off, bottom: y + px(26) },
                    DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
                );
                gdi_text(
                    mem,
                    &m.date,
                    11,
                    FW_NORMAL as i32,
                    th.muted,
                    RECT { left: w - pad - px(112) - off, top: y + px(8), right: w - pad - off, bottom: y + px(27) },
                    DT_RIGHT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
                );
                let show_chip = multi && !m.account_label.trim().is_empty();
                let chip_w = if show_chip {
                    let tw = measure_text_width(&m.account_label, 10, FW_SEMIBOLD as i32);
                    (tw + px(16)).clamp(px(36), px(230))
                } else {
                    0
                };
                let subject_right = w - pad - off - if show_chip { chip_w + px(8) } else { 0 };
                gdi_text(
                    mem,
                    &m.subject,
                    12,
                    FW_NORMAL as i32,
                    th.text,
                    RECT { left: text_left, top: y + px(27), right: subject_right, bottom: y + px(46) },
                    DT_LEFT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
                );
                if show_chip {
                    let chip = RECT {
                        left: w - pad - off - chip_w,
                        top: y + px(29),
                        right: w - pad - off,
                        bottom: y + px(45),
                    };
                    paint_round_rect(
                        mem,
                        chip,
                        px(6),
                        th.accent,
                        th.accent,
                        th.accent,
                        1,
                        if th.dark { 42 } else { 26 },
                        if th.dark { 120 } else { 70 },
                    );
                    gdi_text(
                        mem,
                        &m.account_label,
                        10,
                        FW_SEMIBOLD as i32,
                        th.accent,
                        RECT {
                            left: chip.left + px(6),
                            top: chip.top,
                            right: chip.right - px(6),
                            bottom: chip.bottom,
                        },
                        DT_RIGHT | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
                    );
                }
                let _ = RestoreDC(mem, saved);
                if i + 1 < count && !is_removing {
                    let pen = CreatePen(PS_SOLID, 1, th.border);
                    let op = SelectObject(mem, pen as HGDIOBJ);
                    let _ = MoveToEx(mem, pad + px(44), y + cur_h - 1, null_mut());
                    let _ = LineTo(mem, w - pad, y + cur_h - 1);
                    SelectObject(mem, op);
                    let _ = DeleteObject(pen as HGDIOBJ);
                }
                let _ = RestoreDC(mem, row_saved);
                y += cur_h;
            }
        }

        let _ = BitBlt(hdc, 0, 0, w, h, mem, 0, 0, SRCCOPY);
        let _ = SelectObject(mem, old);
        let _ = DeleteObject(bmp as HGDIOBJ);
        let _ = DeleteDC(mem);
        let _ = EndPaint(hwnd, &ps);
    }
}

unsafe extern "system" fn popup_proc(hwnd: HWND, msg: u32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    match msg {
        WM_PAINT => {
            paint_popup(hwnd);
            0
        }
        WM_ERASEBKGND => 1,
        WM_MOUSEMOVE => {
            let x = (lparam & 0xFFFF) as i16 as i32;
            let y = ((lparam >> 16) & 0xFFFF) as i16 as i32;
            let mut rc: RECT = zeroed();
            GetClientRect(hwnd, &mut rc);
            let (count, selected, open, sel_web) = {
                let want = core().cfg.lock().unwrap().recent_count.clamp(1, 15);
                let rt = core().runtime.lock().unwrap();
                let have = rt.latest.len();
                let rows = popup_rows(want, have);
                let sel = POPUP_SELECTED.with(|c| c.get());
                let web = if sel >= 0 {
                    rt.latest.get(sel as usize).map(|m| !m.web_url.trim().is_empty()).unwrap_or(false)
                } else {
                    false
                };
                (have.min(want).min(rows) as i32, sel, POPUP_OPEN.with(|c| c.get()), web)
            };
            let inside = |r: RECT| x >= r.left && x < r.right && y >= r.top && y < r.bottom;
            let rr = popup_refresh_rect(rc.right);
            let mut hv = -1i32;
            if inside(rr) {
                hv = -2;
            } else {
                let mut on_action = false;
                if selected >= 0 && selected < count && open {
                    let row_y = px(54) + selected * px(POPUP_ROW_H);
                    if POPUP_CONFIRM.with(|c| c.get()) == selected {
                        let (confirm_r, cancel_r) = popup_confirm_rects(rc.right, row_y);
                        if inside(confirm_r) {
                            hv = 102;
                            on_action = true;
                        } else if inside(cancel_r) {
                            hv = 103;
                            on_action = true;
                        }
                    } else {
                        let (web_r, read_r, del_r) = popup_row_action_rects(rc.right, row_y, sel_web);
                        if let Some(wr) = web_r {
                            if inside(wr) {
                                hv = 99;
                                on_action = true;
                            }
                        }
                        if !on_action {
                            if inside(read_r) {
                                hv = 100;
                                on_action = true;
                            } else if inside(del_r) {
                                hv = 101;
                                on_action = true;
                            }
                        }
                    }
                }
                if !on_action && y >= px(54) {
                    let idx = (y - px(54)) / px(POPUP_ROW_H);
                    if idx >= 0 && idx < count {
                        hv = 200 + idx;
                    }
                }
            }
            if POPUP_HOVER.with(|c| c.replace(hv)) != hv {
                let _ = InvalidateRect(hwnd, null(), 0);
            }
            track_mouse_leave(hwnd);
            0
        }
        WM_MOUSELEAVE => {
            if POPUP_HOVER.with(|c| c.replace(-1)) != -1 {
                let _ = InvalidateRect(hwnd, null(), 0);
            }
            0
        }
        WM_LBUTTONDOWN => {
            if POPUP_CLOSING.with(|c| c.get()) {
                return 0;
            }
            let x = (lparam & 0xFFFF) as i16 as i32;
            let y = ((lparam >> 16) & 0xFFFF) as i16 as i32;
            let mut rc: RECT = zeroed();
            GetClientRect(hwnd, &mut rc);
            let inside = |r: RECT| x >= r.left && x < r.right && y >= r.top && y < r.bottom;
            let sel0 = POPUP_SELECTED.with(|c| c.get());
            let open0 = POPUP_OPEN.with(|c| c.get());
            if sel0 >= 0 && open0 {
                let row_y0 = px(54) + sel0 * px(POPUP_ROW_H);
                let in_row = y >= row_y0 && y < row_y0 + px(POPUP_ROW_H);
                if !in_row {
                    if POPUP_CONFIRM.with(|c| c.get()) == sel0 {
                        POPUP_CONFIRM_CLOSING.with(|c| c.set(true));
                        POPUP_CONFIRM_LAST.with(|c| c.set(None));
                    }
                    POPUP_OPEN.with(|c| c.set(false));
                    POPUP_ANIM_LAST.with(|c| c.set(None));
                    POPUP_HOVER.with(|c| c.set(-1));
                    let _ = InvalidateRect(hwnd, null(), 0);
                }
            }
            let rr = popup_refresh_rect(rc.right);
            if inside(rr) {
                restart_worker(core());
                POPUP_REFRESHING.with(|c| c.set(true));
                POPUP_SPIN.with(|c| c.set(0.0));
                let _ = InvalidateRect(hwnd, null(), 0);
                return 0;
            }
            let (count, selected, open, sel_web) = {
                let want = core().cfg.lock().unwrap().recent_count.clamp(1, 15);
                let rt = core().runtime.lock().unwrap();
                let have = rt.latest.len();
                let rows = popup_rows(want, have);
                let sel = POPUP_SELECTED.with(|c| c.get());
                let web = if sel >= 0 {
                    rt.latest.get(sel as usize).map(|m| !m.web_url.trim().is_empty()).unwrap_or(false)
                } else {
                    false
                };
                (have.min(want).min(rows) as i32, sel, POPUP_OPEN.with(|c| c.get()), web)
            };
            if selected >= 0 && selected < count && open && POPUP_CONFIRM.with(|c| c.get()) == selected {
                let row_y = px(54) + selected * px(POPUP_ROW_H);
                let (confirm_r, cancel_r) = popup_confirm_rects(rc.right, row_y);
                if inside(confirm_r) {
                    if !POPUP_CONFIRM_CLOSING.with(|c| c.get()) {
                        start_mail_action(hwnd, selected as usize, false);
                    }
                    return 0;
                }
                if inside(cancel_r) {
                    POPUP_CONFIRM_CLOSING.with(|c| c.set(true));
                    POPUP_CONFIRM_LAST.with(|c| c.set(None));
                    POPUP_HOVER.with(|c| c.set(-1));
                    let _ = InvalidateRect(hwnd, null(), 0);
                    return 0;
                }
                return 0;
            }
            if selected >= 0 && selected < count && open {
                let row_y = px(54) + selected * px(POPUP_ROW_H);
                let (web_r, read_r, del_r) = popup_row_action_rects(rc.right, row_y, sel_web);
                if let Some(wr) = web_r {
                    if inside(wr) {
                        let url = {
                            let rt = core().runtime.lock().unwrap();
                            rt.latest.get(selected as usize).map(|m| m.web_url.clone()).unwrap_or_default()
                        };
                        if !url.is_empty() {
                            open_url(&url);
                        }
                        close_popup_animated(hwnd);
                        return 0;
                    }
                }
                if inside(read_r) {
                    start_mail_action(hwnd, selected as usize, true);
                    return 0;
                }
                if inside(del_r) {
                    POPUP_CONFIRM.with(|c| c.set(selected));
                    POPUP_CONFIRM_T.with(|c| c.set(0.0));
                    POPUP_CONFIRM_LAST.with(|c| c.set(None));
                    POPUP_CONFIRM_CLOSING.with(|c| c.set(false));
                    POPUP_HOVER.with(|c| c.set(-1));
                    let _ = InvalidateRect(hwnd, null(), 0);
                    return 0;
                }
            }
            if y >= px(54) {
                let idx = (y - px(54)) / px(POPUP_ROW_H);
                if idx >= 0 && idx < count {
                    let cur = POPUP_SELECTED.with(|c| c.get());
                    if cur == idx {
                        let next_open = !POPUP_OPEN.with(|c| c.get());
                        POPUP_OPEN.with(|c| c.set(next_open));
                    } else {
                        POPUP_SELECTED.with(|c| c.set(idx));
                        POPUP_SLIDE.with(|c| c.set(0.0));
                        POPUP_OPEN.with(|c| c.set(true));
                    }
                    POPUP_ANIM_LAST.with(|c| c.set(None));
                    let _ = InvalidateRect(hwnd, null(), 0);
                    return 0;
                }
            }
            0
        }
        WM_TIMER => {
            if wparam == 2 {
                if POPUP_CLOSING.with(|c| c.get()) {
                    return 0;
                }
                let down = (GetAsyncKeyState(VK_LBUTTON as i32) as u16 & 0x8000) != 0
                    || (GetAsyncKeyState(VK_RBUTTON as i32) as u16 & 0x8000) != 0;
                if down {
                    let mut pt: POINT = zeroed();
                    GetCursorPos(&mut pt);
                    let target = WindowFromPoint(pt);
                    let w = widget_hwnd();
                    if target != hwnd && (w.is_null() || target != w) {
                        close_popup_animated(hwnd);
                    }
                }
            } else if wparam == 3 {
                let closing = POPUP_CLOSING.with(|c| c.get());
                let cur_v = POPUP_VIS_T.with(|c| c.get());
                let target_v = if closing { 0.0f32 } else { 1.0f32 };
                if (cur_v - target_v).abs() > 0.001 {
                    let now = Instant::now();
                    let dt = POPUP_VIS_LAST.with(|c| {
                        let last = c.get();
                        c.set(Some(now));
                        match last {
                            Some(t) => now.duration_since(t).as_secs_f32().clamp(0.004, 0.05),
                            None => 0.016,
                        }
                    });
                    let dur = if closing { 0.13 } else { 0.16 };
                    let next = if cur_v < target_v {
                        (cur_v + dt / dur).min(target_v)
                    } else {
                        (cur_v - dt / dur).max(target_v)
                    };
                    POPUP_VIS_T.with(|c| c.set(next));
                    let e = next * next * (3.0 - 2.0 * next);
                    let base_y = POPUP_BASE_Y.with(|c| c.get());
                    let off = ((1.0 - e) * (if closing { px(10) } else { px(12) }) as f32) as i32;
                    let mut r: RECT = zeroed();
                    GetWindowRect(hwnd, &mut r);
                    SetWindowPos(
                        hwnd,
                        null_mut(),
                        r.left,
                        base_y + off,
                        0,
                        0,
                        SWP_NOSIZE | SWP_NOACTIVATE | SWP_NOZORDER,
                    );
                    let alpha = (e * 255.0).round().clamp(0.0, 255.0) as u8;
                    let _ = SetLayeredWindowAttributes(hwnd, 0, alpha, LWA_ALPHA);
                    if closing && next <= 0.0 {
                        let _ = DestroyWindow(hwnd);
                        return 0;
                    }
                } else {
                    POPUP_VIS_LAST.with(|c| c.set(None));
                    if closing {
                        let _ = DestroyWindow(hwnd);
                        return 0;
                    }
                }
                let connecting = core().status.lock().unwrap().kind == STATUS_CONNECTING;
                if POPUP_REFRESHING.with(|c| c.get()) && !connecting {
                    POPUP_REFRESHING.with(|c| c.set(false));
                }
                let refreshing = POPUP_REFRESHING.with(|c| c.get()) || connecting;
                let mut rc: RECT = zeroed();
                GetClientRect(hwnd, &mut rc);
                let rr = popup_refresh_rect(rc.right);
                let mut dirty_refresh: Option<RECT> = None;
                if refreshing {
                    let a = (POPUP_SPIN.with(|c| c.get()) + 5.0) % 360.0;
                    POPUP_SPIN.with(|c| c.set(a));
                    dirty_refresh = Some(RECT {
                        left: rr.left - px(2),
                        top: rr.top - px(2),
                        right: rr.right + px(2),
                        bottom: rr.bottom + px(2),
                    });
                } else if POPUP_SPIN.with(|c| c.get()) != 0.0 {
                    POPUP_SPIN.with(|c| c.set(0.0));
                    dirty_refresh = Some(RECT {
                        left: rr.left - px(2),
                        top: rr.top - px(2),
                        right: rr.right + px(2),
                        bottom: rr.bottom + px(2),
                    });
                }
                let mut dirty_full = false;
                let sel = POPUP_SELECTED.with(|c| c.get());
                let open = POPUP_OPEN.with(|c| c.get());
                let cur = POPUP_SLIDE.with(|c| c.get());
                let target = if sel >= 0 && open { 1.0f32 } else { 0.0f32 };
                if (cur - target).abs() > 0.001 {
                    let now = Instant::now();
                    let dt = POPUP_ANIM_LAST.with(|c| {
                        let last = c.get();
                        c.set(Some(now));
                        match last {
                            Some(t) => now.duration_since(t).as_secs_f32().clamp(0.004, 0.05),
                            None => 0.016,
                        }
                    });
                    let step = dt / 0.18;
                    let next = if cur < target { (cur + step).min(target) } else { (cur - step).max(target) };
                    POPUP_SLIDE.with(|c| c.set(next));
                    dirty_full = true;
                } else {
                    if cur != target {
                        POPUP_SLIDE.with(|c| c.set(target));
                        dirty_full = true;
                    }
                    if !open && sel >= 0 && target == 0.0 {
                        POPUP_SELECTED.with(|c| c.set(-1));
                        dirty_full = true;
                    }
                    POPUP_ANIM_LAST.with(|c| c.set(None));
                }
                let confirm_idx = POPUP_CONFIRM.with(|c| c.get());
                if confirm_idx >= 0 {
                    let closing = POPUP_CONFIRM_CLOSING.with(|c| c.get());
                    let cur_c = POPUP_CONFIRM_T.with(|c| c.get());
                    let target_c = if closing { 0.0f32 } else { 1.0f32 };
                    if (cur_c - target_c).abs() > 0.001 {
                        let now = Instant::now();
                        let dt = POPUP_CONFIRM_LAST.with(|c| {
                            let last = c.get();
                            c.set(Some(now));
                            match last {
                                Some(t) => now.duration_since(t).as_secs_f32().clamp(0.004, 0.05),
                                None => 0.016,
                            }
                        });
                        let step = dt / 0.16;
                        let next = if cur_c < target_c {
                            (cur_c + step).min(target_c)
                        } else {
                            (cur_c - step).max(target_c)
                        };
                        POPUP_CONFIRM_T.with(|c| c.set(next));
                        dirty_full = true;
                        if closing && next <= 0.0 {
                            POPUP_CONFIRM.with(|c| c.set(-1));
                            POPUP_CONFIRM_T.with(|c| c.set(0.0));
                            POPUP_CONFIRM_LAST.with(|c| c.set(None));
                            POPUP_CONFIRM_CLOSING.with(|c| c.set(false));
                            POPUP_HOVER.with(|c| c.set(-1));
                        }
                    } else {
                        POPUP_CONFIRM_LAST.with(|c| c.set(None));
                        if closing {
                            POPUP_CONFIRM.with(|c| c.set(-1));
                            POPUP_CONFIRM_T.with(|c| c.set(0.0));
                            POPUP_CONFIRM_CLOSING.with(|c| c.set(false));
                            POPUP_HOVER.with(|c| c.set(-1));
                            dirty_full = true;
                        }
                    }
                }
                let rem = POPUP_REMOVING.with(|c| c.get());
                if rem >= 0 {
                    let cur_t = POPUP_REMOVE_T.with(|c| c.get());
                    if cur_t < 1.0 {
                        let now = Instant::now();
                        let dt = POPUP_REMOVE_LAST.with(|c| {
                            let last = c.get();
                            c.set(Some(now));
                            match last {
                                Some(t) => now.duration_since(t).as_secs_f32().clamp(0.004, 0.05),
                                None => 0.016,
                            }
                        });
                        let next = (cur_t + dt / 0.20).min(1.0);
                        POPUP_REMOVE_T.with(|c| c.set(next));
                        let app = core();
                        let want = app.cfg.lock().unwrap().recent_count.clamp(1, 15);
                        let have = app.runtime.lock().unwrap().latest.len();
                        let rows = popup_rows(want, have);
                        let count = have.min(want).min(rows);
                        let h0 = popup_height_count(count);
                        let h1 = popup_height_count(count.saturating_sub(1));
                        let eased = {
                            let t = next.clamp(0.0, 1.0);
                            t * t * (3.0 - 2.0 * t)
                        };
                        let new_h = h0 + ((h1 - h0) as f32 * eased) as i32;
                        let mut r: RECT = zeroed();
                        GetWindowRect(hwnd, &mut r);
                        let ww = r.right - r.left;
                        let bottom = r.bottom;
                        SetWindowPos(
                            hwnd,
                            null_mut(),
                            r.left,
                            bottom - new_h,
                            ww,
                            new_h,
                            SWP_NOACTIVATE | SWP_NOZORDER,
                        );
                        let _ = InvalidateRect(hwnd, null(), 0);
                        if next >= 1.0 {
                            let key = POPUP_REMOVE_KEY.with(|c| c.borrow().clone());
                            if let Some((ak, rf, uid)) = key {
                                let app = core();
                                let mut rt = app.runtime.lock().unwrap();
                                if let Some(pos) = rt
                                    .latest
                                    .iter()
                                    .position(|m| m.account_key == ak && m.raw_folder == rf && m.uid == uid)
                                {
                                    rt.latest.remove(pos);
                                }
                                rt.unread = rt.unread.saturating_sub(1);
                            }
                            let rgn = CreateRoundRectRgn(0, 0, ww + 1, new_h + 1, px(28), px(28));
                            if !rgn.is_null() {
                                SetWindowRgn(hwnd, rgn, 1);
                            }
                            POPUP_REMOVING.with(|c| c.set(-1));
                            POPUP_REMOVE_T.with(|c| c.set(0.0));
                            POPUP_REMOVE_LAST.with(|c| c.set(None));
                            POPUP_REMOVE_KEY.with(|c| *c.borrow_mut() = None);
                            POPUP_SELECTED.with(|c| c.set(-1));
                            POPUP_SLIDE.with(|c| c.set(0.0));
                            POPUP_OPEN.with(|c| c.set(false));
                            POPUP_HOVER.with(|c| c.set(-1));
                            refresh_all();
                        }
                    }
                }
                if dirty_full {
                    let _ = InvalidateRect(hwnd, null(), 0);
                } else if let Some(mut dr) = dirty_refresh {
                    let _ = InvalidateRect(hwnd, &mut dr, 0);
                }
            }
            0
        }
        WM_KEYDOWN => {
            if wparam == VK_ESCAPE as usize && !POPUP_CLOSING.with(|c| c.get()) {
                close_popup_animated(hwnd);
            }
            0
        }
        WM_CLOSE => {
            close_popup_animated(hwnd);
            0
        }
        WM_DESTROY => {
            POPUP_HOVER.with(|c| c.set(-1));
            POPUP_SPIN.with(|c| c.set(0.0));
            POPUP_REFRESHING.with(|c| c.set(false));
            POPUP_SELECTED.with(|c| c.set(-1));
            POPUP_SLIDE.with(|c| c.set(0.0));
            POPUP_OPEN.with(|c| c.set(false));
            POPUP_ANIM_LAST.with(|c| c.set(None));
            POPUP_REMOVING.with(|c| c.set(-1));
            POPUP_REMOVE_T.with(|c| c.set(0.0));
            POPUP_REMOVE_LAST.with(|c| c.set(None));
            POPUP_REMOVE_KEY.with(|c| *c.borrow_mut() = None);
            POPUP_CONFIRM.with(|c| c.set(-1));
            POPUP_CONFIRM_T.with(|c| c.set(0.0));
            POPUP_CONFIRM_LAST.with(|c| c.set(None));
            POPUP_CONFIRM_CLOSING.with(|c| c.set(false));
            POPUP_VIS_T.with(|c| c.set(0.0));
            POPUP_VIS_LAST.with(|c| c.set(None));
            POPUP_CLOSING.with(|c| c.set(false));
            if POPUP.load(Ordering::SeqCst) == hwnd as isize {
                POPUP.store(0, Ordering::SeqCst);
            }
            let w = widget_hwnd();
            if !w.is_null() && IsWindow(w) != 0 {
                SetWindowPos(
                    w,
                    HWND_TOPMOST,
                    0,
                    0,
                    0,
                    0,
                    SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE,
                );
            }
            0
        }
        _ => DefWindowProcW(hwnd, msg, wparam, lparam),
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
            let _ = KillTimer(hwnd, TIMER_HOVER_TIP);
            hide_tip();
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
            if !HOVER.with(|c| c.replace(true)) {
                track_mouse_leave(hwnd);
                SetTimer(hwnd, TIMER_HOVER_TIP, 450, None);
                let _ = InvalidateRect(hwnd, null(), 0);
            }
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
                } else {
                    let mut pt: POINT = zeroed();
                    GetCursorPos(&mut pt);
                    if is_double_click(pt.x, pt.y) {
                        let action = effective_click_action();
                        if action != "none" {
                            let p = popup_hwnd();
                            if !p.is_null() && IsWindow(p) != 0 {
                                close_popup_animated(p);
                            }
                        }
                        perform_click_action();
                    } else {
                        handle_single_click(true);
                    }
                }
            }
            0
        }
        WM_TIMER => {
            if wparam == TIMER_HOVER_TIP {
                let _ = KillTimer(hwnd, TIMER_HOVER_TIP);
                if HOVER.with(|c| c.get()) && popup_hwnd().is_null() && !MENU_OPEN.with(|c| c.get()) {
                    show_tip();
                }
            }
            0
        }
        WM_MOUSELEAVE => {
            let _ = KillTimer(hwnd, TIMER_HOVER_TIP);
            hide_tip();
            if HOVER.with(|c| c.replace(false)) {
                let _ = InvalidateRect(hwnd, null(), 0);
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
        WM_DESTROY => {
            if WIDGET.load(Ordering::SeqCst) == hwnd as isize {
                WIDGET.store(0, Ordering::SeqCst);
            }
            0
        }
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
                WM_LBUTTONUP => {
                    let mut pt: POINT = zeroed();
                    GetCursorPos(&mut pt);
                    if is_double_click(pt.x, pt.y) {
                        let action = effective_click_action();
                        if action != "none" {
                            let p = popup_hwnd();
                            if !p.is_null() && IsWindow(p) != 0 {
                                close_popup_animated(p);
                            }
                        }
                        perform_click_action();
                    } else {
                        handle_single_click(false);
                    }
                }
                NIN_BALLOONUSERCLICK => {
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
        WM_APP_ACTION => {
            on_action_result();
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
            close_popup();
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
            let t = hwnd_from(TIP.swap(0, Ordering::SeqCst));
            if !t.is_null() && IsWindow(t) != 0 {
                let _ = DestroyWindow(t);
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
        WM_SIZE => {
            settings_update_scrollbar(hwnd);
            let cur = SFORM.with(|f| f.borrow().scroll);
            settings_scroll_to(hwnd, cur);
            0
        }
        WM_VSCROLL => {
            let code = (wparam & 0xFFFF) as i32;
            let cur = SFORM.with(|f| f.borrow().scroll);
            let page = (settings_client_h(hwnd) - px(40)).max(px(40));
            let line = px(56);
            let maxs = settings_max_scroll(hwnd);
            let mut target = cur;
            match code {
                SB_LINEUP => target -= line,
                SB_LINEDOWN => target += line,
                SB_PAGEUP => target -= page,
                SB_PAGEDOWN => target += page,
                SB_THUMBTRACK | SB_THUMBPOSITION => {
                    let mut si: SCROLLINFO = zeroed();
                    si.cbSize = size_of::<SCROLLINFO>() as u32;
                    si.fMask = SIF_TRACKPOS;
                    if GetScrollInfo(hwnd, SB_VERT, &mut si) != 0 {
                        target = si.nTrackPos;
                    }
                }
                SB_TOP => target = 0,
                SB_BOTTOM => target = maxs,
                _ => {}
            }
            settings_scroll_to(hwnd, target.clamp(0, maxs));
            0
        }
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
                        let backdrop = if id == ID_FETCH { th.card } else { th.bg };
            let bgb = CreateSolidBrush(backdrop);
            FillRect(dis.hdc, &dis.rc_item, bgb);
            let _ = DeleteObject(bgb as HGDIOBJ);
            let rc = dis.rc_item;
            let radius = px(10).min((rc.bottom - rc.top) / 2);
            let sh = RECT { left: rc.left, top: rc.top + px(2), right: rc.right, bottom: rc.bottom + px(2) };
            if id == ID_FETCH {
                let loading = SFORM.with(|f| f.borrow().folder_loading);
                let (fg, text) = if loading || disabled {
                    (th.muted, if loading { tr("Загрузка…", "Loading…") } else { tr("Получить папки", "Get folders") })
                } else {
                    (if pressed { rgb(255, 255, 255) } else { th.accent }, tr("Получить папки", "Get folders"))
                };
                if !loading && !disabled && !pressed {
                    fill_round_rect_alpha(dis.hdc, sh, radius, rgb(0, 0, 0), if th.dark { 80 } else { 20 });
                }
                if pressed {
                    fill_round_rect_grad(dis.hdc, rc, radius, th.accent, th.accent2, th.accent2, 1);
                } else {
                    fill_round_rect_grad(
                        dis.hdc,
                        rc,
                        radius,
                        th.card_top,
                        th.card_bottom,
                        if loading || disabled { th.border } else { th.accent },
                        1,
                    );
                }
                gdi_text(
                    dis.hdc,
                    text,
                    12,
                    FW_SEMIBOLD as i32,
                    fg,
                    rc,
                    DT_CENTER | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
                );
                return 1;
            }
            let (fg, text) = if id == ID_SAVE {
                (rgb(255, 255, 255), tr("Сохранить", "Save"))
            } else if id == ID_APPLY {
                (if pressed { rgb(255, 255, 255) } else { th.accent }, tr("Применить", "Apply"))
            } else {
                (th.text, tr("Отмена", "Cancel"))
            };
            if id == ID_SAVE {
                if !pressed {
                    fill_round_rect_alpha(dis.hdc, sh, radius, rgb(0, 0, 0), if th.dark { 110 } else { 36 });
                }
                if pressed {
                    fill_round_rect(dis.hdc, rc, radius, th.accent_pressed, th.accent_pressed, 1);
                } else {
                    fill_round_rect_grad(dis.hdc, rc, radius, th.accent, th.accent2, th.accent2, 1);
                }
            } else if id == ID_APPLY {
                if !pressed {
                    fill_round_rect_alpha(dis.hdc, sh, radius, rgb(0, 0, 0), if th.dark { 70 } else { 20 });
                }
                if pressed {
                    fill_round_rect_grad(dis.hdc, rc, radius, th.accent, th.accent2, th.accent2, 1);
                } else {
                    fill_round_rect_grad(dis.hdc, rc, radius, th.card_top, th.card_bottom, th.accent, 1);
                }
            } else if pressed {
                fill_round_rect(dis.hdc, rc, radius, th.field, th.border, 1);
            } else {
                fill_round_rect_grad(dis.hdc, rc, radius, th.card_top, th.card_bottom, th.border, 1);
            }
            gdi_text(
                dis.hdc,
                text,
                13,
                FW_SEMIBOLD as i32,
                fg,
                rc,
                DT_CENTER | DT_VCENTER | DT_SINGLELINE | DT_END_ELLIPSIS,
            );
            1
        }
        WM_COMMAND => {

            let id = (wparam & 0xFFFF) as usize;
            let code = ((wparam >> 16) & 0xFFFF) as u32;
            match id {
                ID_SAVE => {
                    settings_save(hwnd, true);
                    return 0;
                }
                ID_APPLY => {
                    if code == 0 {
                        settings_save(hwnd, false);
                    }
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
                    settings_ensure_visible(hwnd, id);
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
            let scroll = SFORM.with(|f| f.borrow().scroll);
            pt.y += scroll;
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
                    return 0;
                }
            }
            let maxs = settings_max_scroll(hwnd);
            if maxs > 0 {
                let delta = ((wparam >> 16) as i16) as i32;
                let step = px(64);
                let target = scroll - (delta / 120) * step;
                settings_scroll_to(hwnd, target);
            }
            0
        }
        WM_LBUTTONDOWN => {
            let scroll = SFORM.with(|f| f.borrow().scroll);
            let pt = POINT {
                x: (lparam & 0xFFFF) as i16 as i32,
                y: ((lparam >> 16) & 0xFFFF) as i16 as i32 + scroll,
            };
            let inside = |r: RECT| pt.x >= r.left && pt.x < r.right && pt.y >= r.top && pt.y < r.bottom;
            if inside(footer_link_rect()) {
                open_url(GITHUB_URL);
                return 0;
            }
            if inside(lang_pill_rect()) {
                let cur = SFORM.with(|f| f.borrow().lang_idx);
                if let Some(idx) = pick_language(hwnd, lang_pill_rect(), cur) {
                    SFORM.with(|f| f.borrow_mut().lang_idx = idx);
                    set_lang_en(idx == 1);
                    let title = wide(tr("MailDock — настройки", "MailDock — Settings"));
                    let _ = SetWindowTextW(hwnd, title.as_ptr());
                    let _ = InvalidateRect(hwnd, null(), 0);
                }
                return 0;
            }
            if inside(theme_pill_rect()) {
                let cur = SFORM.with(|f| f.borrow().theme_idx);
                if let Some(idx) = show_theme_menu(hwnd, theme_pill_rect(), cur) {
                    SFORM.with(|f| f.borrow_mut().theme_idx = idx);
                    apply_dark(resolve_dark(idx));
                }
                return 0;
            }
            if inside(notify_mode_rect()) {
                let cur = SFORM.with(|f| f.borrow().notify_idx);
                if let Some(idx) = pick_notify_mode(hwnd, notify_mode_rect(), cur) {
                    SFORM.with(|f| f.borrow_mut().notify_idx = idx);
                    let _ = InvalidateRect(hwnd, null(), 0);
                }
                return 0;
            }
            if inside(badge_color_rect()) {
                let cur = SFORM.with(|f| f.borrow().badge_idx);
                if let Some(idx) = pick_badge_color(hwnd, badge_color_rect(), cur) {
                    SFORM.with(|f| f.borrow_mut().badge_idx = idx);
                    let _ = InvalidateRect(hwnd, null(), 0);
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
            if inside(account_selector_rect()) {
                let (labels, cur) = SFORM.with(|f| {
                    let f = f.borrow();
                    let labels: Vec<String> = f
                        .accounts
                        .iter()
                        .enumerate()
                        .map(|(i, d)| format!("{}: {}", i + 1, account_label(&d.account)))
                        .collect();
                    (labels, f.account_idx)
                });
                if let Some(idx) = pick_account(hwnd, account_selector_rect(), cur, &labels) {
                    if idx != cur {
                        switch_account(hwnd, idx);
                    }
                }
                return 0;
            }
            if inside(account_add_rect()) {
                sync_edit_into_account(hwnd);
                stash_current_draft();
                FOLDER_FETCH_GEN.fetch_add(1, Ordering::SeqCst);
                *FOLDER_RESULT.get_or_init(|| Mutex::new(None)).lock().unwrap() = None;
                let new_idx = SFORM.with(|f| {
                    let mut f = f.borrow_mut();
                    f.accounts.push(AccountDraft::default());
                    f.accounts.len() - 1
                });
                load_account_fields(hwnd, new_idx);
                let h = GetDlgItem(hwnd, ID_NAME as i32);
                if !h.is_null() {
                    let _ = SetFocus(h);
                }
                let _ = InvalidateRect(hwnd, null(), 0);
                return 0;
            }
            if inside(account_del_rect()) {
                let can = SFORM.with(|f| f.borrow().accounts.len() > 1);
                if can {
                    sync_edit_into_account(hwnd);
                    FOLDER_FETCH_GEN.fetch_add(1, Ordering::SeqCst);
                    *FOLDER_RESULT.get_or_init(|| Mutex::new(None)).lock().unwrap() = None;
                    let new_idx = SFORM.with(|f| {
                        let mut f = f.borrow_mut();
                        let i = f.account_idx.min(f.accounts.len() - 1);
                        f.accounts.remove(i);
                        let ni = i.min(f.accounts.len() - 1);
                        f.account_idx = ni;
                        ni
                    });
                    load_account_fields(hwnd, new_idx);
                    let _ = InvalidateRect(hwnd, null(), 0);
                }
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
            if inside(mail_style_rect()) {
                let cur = SFORM.with(|f| f.borrow().unread_idx);
                if let Some(idx) = pick_mail_style(hwnd, mail_style_rect(), cur) {
                    SFORM.with(|f| f.borrow_mut().unread_idx = idx);
                    let _ = InvalidateRect(hwnd, null(), 0);
                }
                return 0;
            }
            if SFORM.with(|f| {
                let b = f.borrow();
                b.folders_loaded && !b.folder_loading && b.folder_error.is_none() && !b.folders.is_empty()
            }) {
                let inv = SFORM.with(|f| folder_invert_rect(&f.borrow()));
                if inside(inv) {
                    SFORM.with(|f| {
                        let mut f = f.borrow_mut();
                        for c in f.checked.iter_mut() {
                            *c = !*c;
                        }
                    });
                    let _ = InvalidateRect(hwnd, null(), 0);
                    return 0;
                }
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
                    for row in 0..FOLDER_ROWS {
                        for col in 0..2 {
                            let idx = page * FOLDER_PAGE_SIZE + row * 2 + col;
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
                let sc = folder_scroll_rect();
                if inside(sc) {
                    let pages = SFORM.with(|f| folder_pages(&f.borrow()));
                    let track_w = (sc.right - sc.left).max(1);
                    let page = ((pt.x - sc.left) * pages as i32 / track_w).clamp(0, pages as i32 - 1) as usize;
                    SFORM.with(|f| f.borrow_mut().folder_page = page);
                    let _ = InvalidateRect(hwnd, null(), 0);
                    return 0;
                }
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
            set_lang_en(core().cfg.lock().unwrap().language == "en");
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
    wc.style = CS_HREDRAW | CS_VREDRAW | if name == CLASS_POPUP || name == CLASS_DROPDOWN { CS_DROPSHADOW } else { 0 };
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
    gdiplus_init();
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
    set_lang_en(cfg.language == "en");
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
        register_class(CLASS_POPUP, Some(popup_proc), null_mut(), arrow);
        register_class(CLASS_TIP, Some(tip_proc), null_mut(), arrow);
        register_class(CLASS_DROPDOWN, Some(dropdown_proc), null_mut(), arrow);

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
            let s = settings_hwnd();
            let in_settings = !s.is_null()
                && IsWindow(s) != 0
                && (msg.hwnd == s || IsChild(s, msg.hwnd) != 0);
            if in_settings {
                if msg.message == WM_KEYDOWN {
                    if msg.wParam == VK_ESCAPE as usize {
                        let _ = DestroyWindow(s);
                        continue;
                    }
                    if msg.wParam == VK_RETURN as usize {
                        SendMessageW(s, WM_COMMAND, ID_SAVE as WPARAM, 0);
                        continue;
                    }
                }
                if IsDialogMessageW(s, &mut msg) != 0 {
                    continue;
                }
            }
            let _ = TranslateMessage(&msg);
            DispatchMessageW(&msg);
        }
    }
}
