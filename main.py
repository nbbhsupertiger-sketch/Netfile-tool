import tkinter as tk
from tkinter import ttk
from tkinter import messagebox, scrolledtext, filedialog
import sqlite3
import hashlib
import os
import threading
import socket
import time
import struct
import sys
import re
from queue import Queue  # 用于线程间安全通信

# ==========================================
#               全局配置常量
# ==========================================
NETWORK_PORT = 65432  # 文件传输使用的端口号
HANDSHAKE_SIGNAL = b"FT_READY"  # 客户端和服务器用于互相认证的魔术字节
RETRY_COUNT = 3  # 客户端尝试重连接收端的最大次数
RETRY_DELAY = 2  # 每次重连尝试之间的间隔时间（秒）
LAST_IP_FILE = 'last_ip.txt'  # 存储上次成功连接的IP地址的文件名
SOCKET_TIMEOUT = 10  # 网络Socket连接和操作的通用超时时间（秒）


# ==========================================
#               辅助工具函数
# ==========================================

def get_local_ip():
    """
    获取本机在局域网中的IP地址。
    通过尝试连接一个外部地址（如 8.8.8.8）来确定用于出站连接的本地 IP。
    """
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("8.8.8.8", 80))
        IP = s.getsockname()[0]
    except Exception:
        IP = '127.0.0.1'
    finally:
        s.close()
    return IP


# ==========================================
#            数据库与认证模块
# ==========================================
# 保证了每次操作都新建和关闭连接，避免 sqlite3 跨线程访问错误。

def get_db_connection():
    """创建并返回一个新的 SQLite 数据库连接。"""
    return sqlite3.connect('users.db')


def create_table():
    """初始化数据库表结构，用于存储用户账号信息。"""
    try:
        with get_db_connection() as conn:
            cursor = conn.cursor()
            cursor.execute('''
                CREATE TABLE IF NOT EXISTS users (
                    id INTEGER PRIMARY KEY,
                    username TEXT UNIQUE NOT NULL,
                    password_hash BLOB NOT NULL
                )
            ''')
            conn.commit()
    except Exception as e:
        print(f"CRITICAL: 数据库初始化失败 - {e}")


def hash_password(password):
    """使用 PBKDF2 SHA256 算法对密码进行加盐哈希。"""
    salt = os.urandom(32)
    key = hashlib.pbkdf2_hmac('sha256', password.encode('utf-8'), salt, 100000)
    return salt + key


def verify_password(password, stored_hash):
    """验证用户输入的密码是否与存储的哈希值匹配。"""
    salt = stored_hash[:32]
    key = stored_hash[32:]
    new_key = hashlib.pbkdf2_hmac('sha256', password.encode('utf-8'), salt, 100000)
    return new_key == key


def register_user(username, password):
    """执行用户注册逻辑，包含严格的用户名和密码格式校验。"""
    if not username or not password:
        return False, "用户名和密码不能为空。"

    # 校验：2-4个简体中文
    if not re.match(r'^[\u4e00-\u9fa5]{2,4}$', username):
        return False, "名称格式错误：必须是 2 到 4 个简体中文汉字。"

    # 校验：6-8位，必须包含大小写字母和数字
    if not (6 <= len(password) <= 8):
        return False, "密码长度必须在 6 到 8 位之间。"
    if not re.match(r'^(?=.*[A-Z])(?=.*[a-z])(?=.*\d).*$', password):
        return False, "密码格式错误：必须包含大写、小写字母和数字。"

    try:
        password_hash = hash_password(password)
        with get_db_connection() as conn:
            cursor = conn.cursor()
            cursor.execute("INSERT INTO users (username, password_hash) VALUES (?, ?)",
                           (username, password_hash))
            conn.commit()
            return True, "注册成功！"
    except sqlite3.IntegrityError:
        return False, "该用户名已存在。"
    except Exception as e:
        return False, f"注册系统错误: {e}"


def login_user(username, password):
    """执行用户登录逻辑。"""
    try:
        with get_db_connection() as conn:
            cursor = conn.cursor()
            cursor.execute("SELECT password_hash FROM users WHERE username = ?", (username,))
            row = cursor.fetchone()

        if row and verify_password(password, row[0]):
            return True, "登录成功"
        return False, "用户名或密码错误"
    except Exception as e:
        return False, f"登录系统错误: {e}"


# ==========================================
#              主应用程序类
# ==========================================

class NetworkApp:
    def __init__(self, master):
        self.master = master
        master.title("极速文件传输助手 - 安全版")
        master.geometry("600x450")

        # 初始化环境
        create_table()
        self.local_ip = get_local_ip()
        self.username = None
        self.current_frame = None

        # 加载上次连接的IP
        self.last_target_ip = self._load_last_ip()

        # UI/UX 优化: 配置样式和字体
        self._configure_style()

        # 核心状态变量
        self.transfer_vars = {
            'selected_file_path': "",
            'server_sock': None,  # 监听Socket
            'log_text': None,
            'progress_bar': None,
            'is_running': True,  # 标记应用是否在运行，用于安全退出
            'path_queue': Queue()  # 用于接收端线程安全地获取用户选择的保存路径
        }

        self.show_login_frame()

    # --- UI/UX 样式配置 ---
    def _configure_style(self):
        """配置应用程序的风格和默认字体，以增强跨平台一致性。"""
        style = ttk.Style(self.master)

        default_font = ("Arial", 10)
        title_font = ("Arial", 16, "bold")

        # 统一设置 ttk 控件字体
        style.configure('.', font=default_font)
        style.configure('TButton', padding=6, font=default_font)
        style.configure('TEntry', padding=5, font=default_font)
        style.configure('TLabel', font=default_font)

        # 标题的特殊样式
        style.configure('Title.TLabel', font=title_font)

        # 优化进度条样式
        style.configure('TProgressbar', thickness=15)

        # 确保所有 tk.Label 也能使用相似的字体
        self.master.option_add('*Font', default_font)

        # 设定一个默认的背景色
        self.master.config(bg='#f0f0f0')

        # --- 持久化存储 ---

    def _load_last_ip(self):
        """从本地文件加载上次成功连接的IP地址。"""
        try:
            if os.path.exists(LAST_IP_FILE):
                with open(LAST_IP_FILE, 'r') as f:
                    return f.read().strip()
        except:
            pass
        return ""

    def _save_last_ip(self, ip):
        """将当前成功连接的IP地址保存到本地文件。"""
        try:
            with open(LAST_IP_FILE, 'w') as f:
                f.write(ip)
            self.last_target_ip = ip
        except:
            pass

    # --- 界面管理 ---
    def _clear_frame(self):
        if self.current_frame:
            self.current_frame.destroy()

    def _create_base_frame(self, title, size="600x600"):
        """创建新的 Frame 并设置主窗口标题和大小，统一背景色。"""
        self._clear_frame()
        self.master.title(title)
        self.master.geometry(size)
        frame = tk.Frame(self.master, padx=20, pady=20, bg=self.master.cget('bg'))
        frame.pack(fill='both', expand=True)
        self.current_frame = frame
        return frame

    # --- 登录注册界面 ---
    def toggle_password_visibility(self):
        """切换密码输入框的显示/隐藏状态。"""
        if self.login_pass_entry['show'] == '*':
            self.login_pass_entry.config(show='')
            self.toggle_pass_btn.config(text="隐藏")
        else:
            self.login_pass_entry.config(show='*')
            self.toggle_pass_btn.config(text="显示")

    def show_login_frame(self):
        frame = self._create_base_frame("登录", "500x450")

        # UI/UX 统一: 标题风格和更大的顶部间距
        ttk.Label(frame, text="用户登录", style='Title.TLabel').pack(pady=(30, 40))

        # 使用 Frame 居中输入区域
        input_frame = tk.Frame(frame, bg=self.master.cget('bg'))
        input_frame.pack(pady=10)

        # --- 用户名输入 (使用 grid 统一对齐) ---
        ttk.Label(input_frame, text="账户:").grid(row=0, column=0, padx=10, pady=10, sticky='e')
        self.login_user_entry = ttk.Entry(input_frame, width=25)
        self.login_user_entry.grid(row=0, column=1, padx=(0, 5), pady=10, sticky='w')

        # --- 密码输入 (带切换按钮) ---
        ttk.Label(input_frame, text="密码:").grid(row=1, column=0, padx=10, pady=10, sticky='e')

        self.login_pass_entry = ttk.Entry(input_frame, show="*", width=25)
        self.login_pass_entry.grid(row=1, column=1, padx=(0, 5), pady=10, sticky='w')

        self.toggle_pass_btn = tk.Button(input_frame,
                                         text="显示",
                                         command=self.toggle_password_visibility,
                                         relief=tk.FLAT,
                                         fg="gray",
                                         width=5)
        self.toggle_pass_btn.grid(row=1, column=2, padx=(0, 10), pady=10, sticky='w')

        # --- 按钮和跳转 ---
        ttk.Button(frame, text="提交登录", command=self.handle_login, width=12).pack(pady=30)

        tk.Button(frame, text="注册账号", command=self.show_register_frame, fg="#1e90ff", relief="flat",
                  cursor="hand2").pack()

    def show_register_frame(self):
        frame = self._create_base_frame("注册", "500x450")

        # UI/UX 统一: 标题风格和间距
        ttk.Label(frame, text="用户注册", style='Title.TLabel').pack(pady=(30, 40))

        # 使用 Frame 居中输入区域
        input_frame = tk.Frame(frame, bg=self.master.cget('bg'))
        input_frame.pack(pady=10)

        # --- 用户名输入 (布局调整以匹配图片) ---
        # 标签左对齐 (sticky="w") 并增大右侧间距
        ttk.Label(input_frame, text="账户:").grid(row=0, column=0, sticky="w", padx=(10, 20), pady=10)
        self.reg_user_entry = ttk.Entry(input_frame, width=25)
        self.reg_user_entry.grid(row=0, column=1, padx=(0, 5), pady=10, sticky='w')

        # --- 密码输入 (布局调整以匹配图片) ---
        ttk.Label(input_frame, text="密码:").grid(row=1, column=0, sticky="w", padx=(10, 20), pady=10)
        self.reg_pass_entry = ttk.Entry(input_frame, width=25)
        self.reg_pass_entry.grid(row=1, column=1, padx=(0, 5), pady=10, sticky='w')

        # --- 按钮和跳转 (居中对齐) ---
        ttk.Button(frame, text="提交注册", command=self.handle_register, width=12).pack(pady=30)

        tk.Button(frame, text="返回登录", command=self.show_login_frame, fg="#1e90ff", relief="flat",
                  cursor="hand2").pack()

    def handle_login(self):
        u, p = self.login_user_entry.get(), self.login_pass_entry.get()
        ok, msg = login_user(u, p)
        if ok:
            self.username = u
            self.show_main_menu()
        else:
            messagebox.showerror("错误", msg)

    def handle_register(self):
        u, p = self.reg_user_entry.get(), self.reg_pass_entry.get()
        ok, msg = register_user(u, p)
        if ok:
            messagebox.showinfo("成功", msg)
            self.show_login_frame()
        else:
            messagebox.showerror("错误", msg)

    # --- 主菜单 ---
    def show_main_menu(self):
        frame = self._create_base_frame(f"欢迎 - {self.username}", "600x450")

        # UI/UX 优化: 标题和间距
        ttk.Label(frame, text=f"你好, {self.username}!", style='Title.TLabel').pack(pady=(30, 40))

        # 按钮增大
        ttk.Button(frame, text="➡️ 我要发送文件 (客户端)", command=self.show_sender_frame, width=35).pack(pady=15,
                                                                                                          ipady=8)
        ttk.Button(frame, text="📥 我要接收文件 (服务器)", command=self.show_receiver_frame, width=35).pack(pady=15,
                                                                                                           ipady=8)

        tk.Button(frame, text="退出登录", command=self.show_login_frame, fg="red", relief="flat", cursor="hand2").pack(
            pady=30)

    # --- 核心功能 UI 组件 ---
    def _setup_log_ui(self, frame):
        """创建日志和进度条组件。"""
        self.transfer_vars['progress_bar'] = ttk.Progressbar(frame, orient="horizontal", length=450, mode="determinate")
        self.transfer_vars['progress_bar'].pack(pady=10)

        self.transfer_vars['log_text'] = scrolledtext.ScrolledText(frame, height=10, state='disabled')
        self.transfer_vars['log_text'].pack(pady=5, fill='both', expand=True)

    def log(self, msg, color="black", append=True):
        """线程安全的日志记录函数。"""

        def _update():
            txt = self.transfer_vars.get('log_text')
            if not txt: return
            txt.config(state='normal')
            if not append: txt.delete('1.0', tk.END)

            timestamp = time.strftime('%H:%M:%S')
            txt.insert(tk.END, f"[{timestamp}] {msg}\n", color)

            # 配置颜色标签
            txt.tag_config('red', foreground='red')
            txt.tag_config('green', foreground='green')
            txt.tag_config('blue', foreground='blue')
            txt.tag_config('orange', foreground='#FF8C00')

            txt.see(tk.END)
            txt.config(state='disabled')

        self.master.after(0, _update)

    def set_progress(self, current, total=None):
        """线程安全的进度条更新函数。"""

        def _update():
            bar = self.transfer_vars.get('progress_bar')
            if not bar: return
            if total and total > 0:
                bar['value'] = (current / total) * 100
                bar['maximum'] = 100
            else:
                bar['value'] = 0
                bar['maximum'] = 100

        self.master.after(0, _update)

    # ==========================================
    #              发送端 (客户端)
    # ==========================================
    def show_sender_frame(self):
        frame = self._create_base_frame("发送文件", "600x650")
        tk.Button(frame, text="< 返回", command=self.show_main_menu, relief="flat").pack(anchor="nw")

        # --- 替换：IP 设置区 - 使用 Frame 和 Grid 确保对齐 ---
        ip_input_frame = tk.Frame(frame, bg=self.master.cget('bg'))
        ip_input_frame.pack(fill='x', anchor='nw', pady=(10, 5))

        # 标签：使用 sticky='s' (South) 确保文本底部与输入框底部对齐
        ttk.Label(ip_input_frame, text="接收端 IP:", font=("Arial", 10, "bold")).grid(
            row=0, column=0, sticky='w s', padx=(0, 10), pady=0
        )

        # 输入框：默认居中，但通过 grid 确保在同一行
        self.ip_entry = ttk.Entry(ip_input_frame, width=60)
        self.ip_entry.insert(0, self.last_target_ip)
        self.ip_entry.grid(row=0, column=1, sticky='w', padx=(0, 0), pady=0)

        # 确保 Frame 内部的布局生效
        ip_input_frame.grid_columnconfigure(0, weight=0)  # 标签不拉伸
        ip_input_frame.grid_columnconfigure(1, weight=1)  # 输入框可以拉伸
        # --- 结束替换 ---

        # 文件选择区 (保持不变)
        file_frame = tk.Frame(frame, bg=self.master.cget('bg'))
        file_frame.pack(fill='x', pady=10)

        ttk.Button(file_frame, text="选择文件...", command=self.select_file).pack(side=tk.LEFT, padx=10)

        # UI/UX 优化: 突出显示文件信息
        self.file_label = ttk.Label(file_frame, text="未选择文件", foreground="red", font=("Arial", 11, "bold"))
        self.file_label.pack(side=tk.LEFT, fill='x', expand=True)

        self.send_btn = ttk.Button(frame, text="🚀 开始发送文件", command=self.start_send_thread, state="disabled",
                                   width=40)
        self.send_btn.pack(pady=20, ipady=10)

        self._setup_log_ui(frame)

    def select_file(self):
        """打开文件对话框选择要发送的文件。"""
        path = filedialog.askopenfilename()
        if path:
            self.transfer_vars['selected_file_path'] = path
            size = os.path.getsize(path)
            # 成功选择后显示绿色和文件大小
            self.file_label.config(text=f"✅ {os.path.basename(path)} ({size / 1024:.1f} KB)", foreground="green")
            self.send_btn.config(state="normal")
        else:
            self.file_label.config(text="未选择文件", foreground="gray")
            self.send_btn.config(state="disabled")

    def start_send_thread(self):
        """在新的线程中启动客户端发送逻辑，避免阻塞主 UI 线程。"""
        target_ip = self.ip_entry.get().strip()
        # IP 格式校验
        if not re.match(r'^\d{1,3}\.\d{1,3}\.\d{1,3}\.\d{1,3}$', target_ip):
            self.log("IP 地址格式错误！", "red")
            return

        file_path = self.transfer_vars['selected_file_path']
        if not os.path.exists(file_path):
            self.log("文件不存在！", "red")
            return

        self.send_btn.config(state="disabled")
        threading.Thread(target=self._client_logic, args=(target_ip, file_path), daemon=True).start()

    def _client_logic(self, target_ip, file_path):
        """客户端发送文件的核心逻辑，包含重连和协议处理。"""
        sock = None
        self.log(f"准备发送文件到 {target_ip}...", "blue", append=False)

        # --- 1. 重连机制 ---
        connected = False
        for i in range(RETRY_COUNT):
            try:
                self.log(f"尝试连接 (第 {i + 1}/{RETRY_COUNT} 次)...")
                sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
                sock.settimeout(SOCKET_TIMEOUT)
                sock.connect((target_ip, NETWORK_PORT))
                connected = True
                break
            except Exception as e:
                self.log(f"连接失败: {e}", "orange")
                if sock: sock.close()
                time.sleep(RETRY_DELAY)

        if not connected:
            self.log("无法连接到接收端，请检查IP或网络。", "red")
            self.master.after(0, lambda: self.send_btn.config(state="normal"))
            return

        # 连接成功，保存IP
        self._save_last_ip(target_ip)

        try:
            # --- 2. 握手协议 ---
            self.log("正在握手...", "blue")
            sock.sendall(HANDSHAKE_SIGNAL)
            resp = sock.recv(len(HANDSHAKE_SIGNAL))
            if resp != HANDSHAKE_SIGNAL:
                raise Exception("握手验证失败：对方可能不是本软件。")

            # --- 3. 发送元数据 (文件名和文件大小) ---
            filename = os.path.basename(file_path)
            filesize = os.path.getsize(file_path)

            # 协议包头: [文件名长度(4字节)][文件名][文件大小(8字节)]
            filename_bytes = filename.encode('utf-8')
            header = struct.pack('<I', len(filename_bytes)) + filename_bytes + struct.pack('<Q', filesize)
            sock.sendall(header)

            # --- 4. 发送内容 ---
            self.log(f"开始传输: {filename}", "green")
            with open(file_path, 'rb') as f:
                sent = 0
                while sent < filesize:
                    chunk = f.read(4096)
                    if not chunk: break
                    sock.sendall(chunk)
                    sent += len(chunk)
                    self.set_progress(sent, filesize)

            # 校验是否发送完整
            if sent == filesize:
                self.log("发送完毕！", "green")
            else:
                self.log("发送中断，文件未完整传输。", "red")

        except Exception as e:
            self.log(f"传输中断: {e}", "red")
        finally:
            if sock: sock.close()
            # 恢复按钮状态和进度条
            self.master.after(0, lambda: self.send_btn.config(state="normal"))
            self.set_progress(0, 1)

    # ==========================================
    #              接收端 (服务器)
    # ==========================================
    def show_receiver_frame(self):
        frame = self._create_base_frame("接收文件", "600x600")
        tk.Button(frame, text="< 返回", command=self.show_main_menu, relief="flat").pack(anchor="nw")

        info_frame = tk.LabelFrame(frame, text="本机信息", padx=10, pady=10)
        info_frame.pack(fill="x", pady=10)

        # UI/UX 优化: 突出显示本机IP
        ttk.Label(info_frame, text=f"IP地址: {self.local_ip}", font=("Arial", 14, "bold"),
                  foreground="darkgreen").pack()
        ttk.Label(info_frame, text="请告诉发送方输入此IP", foreground="gray").pack()

        self.server_btn = ttk.Button(frame, text="启动接收服务", command=self.toggle_server)
        self.server_btn.pack(pady=20, ipadx=20)

        self._setup_log_ui(frame)

    def toggle_server(self):
        """启动或停止接收服务。"""
        if self.transfer_vars['server_sock']:
            # 停止服务
            try:
                self.transfer_vars['server_sock'].close()
            except:
                pass
            self.transfer_vars['server_sock'] = None
            self.server_btn.config(text="启动接收服务")
            self.log("服务已停止。", "red")
        else:
            # 启动服务
            self.server_btn.config(text="停止服务")
            threading.Thread(target=self._server_logic, daemon=True).start()

    def _ask_for_save_path_in_main_thread(self, initial_filename):
        """
        线程安全地在主 UI 线程中调用文件保存对话框。
        将结果放入队列中供子线程获取。
        """

        def run_dialog():
            # filedialog 必须在主线程调用
            path = filedialog.asksaveasfilename(initialfile=initial_filename, title="选择保存接收文件的位置")
            self.transfer_vars['path_queue'].put(path)

        self.master.after(0, run_dialog)

    def _server_logic(self):
        """服务器接收文件的核心逻辑，包括监听、连接处理和文件接收。"""
        s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.transfer_vars['server_sock'] = s

        try:
            s.bind(('', NETWORK_PORT))
            s.listen(1)
            self.log(f"正在监听端口 {NETWORK_PORT}...", "blue", append=False)

            # 等待连接 (阻塞)
            conn, addr = s.accept()
            with conn:
                conn.settimeout(SOCKET_TIMEOUT + 5)
                self.log(f"连接来自: {addr[0]}", "green")

                # --- 1. 握手 ---
                signal = conn.recv(len(HANDSHAKE_SIGNAL))
                if signal != HANDSHAKE_SIGNAL:
                    self.log("非法连接，握手失败。", "red")
                    return
                conn.sendall(HANDSHAKE_SIGNAL)

                # --- 2. 接收元数据 ---
                # 读取文件名长度 (4字节)
                len_bytes = self._recv_all(conn, 4)
                if not len_bytes: return
                fname_len = struct.unpack('<I', len_bytes)[0]

                # 读取文件名
                fname = self._recv_all(conn, fname_len).decode('utf-8')

                # 读取文件大小 (8字节)
                size_bytes = self._recv_all(conn, 8)
                if not size_bytes: return
                filesize = struct.unpack('<Q', size_bytes)[0]

                # --- 3. 获取保存路径 (线程安全) ---
                self._ask_for_save_path_in_main_thread(fname)
                # 阻塞等待用户选择
                save_path = self.transfer_vars['path_queue'].get()

                if not save_path:
                    self.log("用户取消保存，连接中断。", "red")
                    return

                self.log(f"准备接收: {fname} ({filesize} bytes), 将保存到: {os.path.basename(save_path)}", "blue")

                # --- 4. 接收内容 ---
                received = 0
                with open(save_path, 'wb') as f:
                    while received < filesize:
                        chunk_size = min(4096, filesize - received)
                        data = conn.recv(chunk_size)
                        if not data:
                            break
                        f.write(data)
                        received += len(data)
                        self.set_progress(received, filesize)

                if received == filesize:
                    self.log(f"文件接收成功！已保存为: {os.path.basename(save_path)}", "green")
                    messagebox.showinfo("成功", f"文件 {fname} 接收完成！")
                else:
                    self.log(f"文件接收不完整！已接收 {received} / {filesize} 字节。", "red")

        except OSError:
            # socket.close() 或超时导致的连接关闭，是正常退出流程
            pass
        except Exception as e:
            self.log(f"服务端错误: {e}", "red")
        finally:
            if self.transfer_vars['server_sock']:
                self.transfer_vars['server_sock'].close()
                self.transfer_vars['server_sock'] = None
            # 恢复 UI 状态
            self.master.after(0, lambda: self.server_btn.config(text="启动接收服务"))
            self.set_progress(0, 1)

    def _recv_all(self, sock, n):
        """确保从 socket 接收到指定数量的字节 (n)。"""
        data = b''
        while len(data) < n:
            try:
                packet = sock.recv(n - len(data))
            except socket.timeout:
                self.log("接收数据超时。", "red")
                return None

            if not packet:
                # 连接关闭或断开
                return None
            data += packet
        return data


# ==========================================
#                程序入口
# ==========================================
if __name__ == "__main__":
    root = tk.Tk()
    app = NetworkApp(root)


    def on_closing():
        """程序关闭时的清理函数，确保所有网络资源安全释放。"""
        app.transfer_vars['is_running'] = False

        if app.transfer_vars.get('server_sock'):
            try:
                app.transfer_vars['server_sock'].close()
            except:
                pass

        root.destroy()
        sys.exit(0)


    root.protocol("WM_DELETE_WINDOW", on_closing)
    root.mainloop()

    # pyinstaller --onefile --windowed --name "文件传输助手"main.py  打包