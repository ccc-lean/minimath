# 幾何學可以有不同的公理系統 — 互動電子書

一本給初學者的互動電子書：同一條畢氏定理，Hilbert 與 Tarski 各用一套完全不同的公理系統證明出來。書裡的 Lean 程式每一行都有解說——滑鼠移到某一行上，那一行會亮起來，旁邊浮現這一行的白話說明（這行在說什麼、每個符號是什麼意思）；手機點按該行也可以看。

## 內容

- 第 0 章　前言：這本書怎麼讀
- 第 1 章　什麼是公理系統？
- 第 2 章　歐幾里得留下的問題
- 第 3 章　Hilbert 的系統：把幾何寫成五組規則
- 第 4 章　Tarski 的系統：只用兩個概念
- 第 5 章　兩套系統對照表
- 第 6 章　畢氏定理的證明之路
- 第 7 章　電腦怎麼檢查證明？（含誠實說明）
- 第 8 章　自己動手做（練習與解答）
- 附錄　公理清單、詞彙表、檔案說明

書中 Lean 程式碼片段全部取自 `hilbert_pythagoras.lean` 與 `tarski_pythagoras.lean`（擴充版 v2，Lean 4.36.0、核心函式庫、無 sorry）的實際內容。

## 檔案

- `index.html` — 書的本體（單一檔案，含全部章節）
- `assets/style.css` — 樣式
- `assets/book.js` — 互動邏輯（Lean 程式逐行解說浮現框、KaTeX 與 Mermaid 初始化）
- `check_lines.py` — 檢查每一行 Lean 程式都有解說（`python3 check_lines.py`）

數學式用 [KaTeX](https://katex.org/) 渲染，圖表用 [Mermaid](https://mermaid.js.org/) 渲染，兩者都從 jsDelivr CDN 載入（需連網）。除此之外沒有任何外部資源，也沒有建置步驟。

## 本機預覽

```bash
cd geometry-book
python3 -m http.server 8000
# 瀏覽器打開 http://localhost:8000/
```

## 上傳到 GitHub Pages

1. 在 GitHub 上開一個新的 repository（例如 `geometry-book`），把這個資料夾的內容推上去：
   ```bash
   cd geometry-book
   git init
   git add .
   git commit -m "互動電子書：幾何學的兩種公理系統"
   git branch -M main
   git remote add origin https://github.com/你的帳號/geometry-book.git
   git push -u origin main
   ```
2. 到 repository 的 **Settings → Pages**。
3. **Build and deployment → Source** 選 **Deploy from a branch**，Branch 選 `main`，資料夾選 `/ (root)`，按 **Save**。
4. 等一兩分鐘，打開顯示的網址（例如 `https://你的帳號.github.io/geometry-book/`）即可閱讀。
5. 之後每次更新內容，只要 `git push`，GitHub Pages 就會自動重新部署。

注意：本書只用相對路徑引用 `assets/`，放在 repository 根目錄或子資料夾（例如 `docs/`，Pages 設定選 `/docs`）都可以正常顯示。
