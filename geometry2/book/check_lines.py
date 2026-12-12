#!/usr/bin/env python3
"""驗證 index.html 的 Lean 程式逐行解說：
- 每塊 .lean-block 的每一行程式都被包成 .code-line
- 每個非空行都有非空的 data-tip 解說
- 沒有殘留的舊配對標記（data-pair / pair-panel / pair-hint）
用法：python3 check_lines.py [index.html 路徑]
"""
import html
import re
import sys

path = sys.argv[1] if len(sys.argv) > 1 else "index.html"
doc = open(path, encoding="utf-8").read()

ok = True

# 舊配對機制不應殘留
for marker in ("data-pair", "pair-panel", "pair-hint", 'class="pair'):
    if marker in doc:
        print(f"FAIL: 殘留舊配對標記 {marker!r}")
        ok = False

blocks = re.findall(r'<figure class="lean-block">\s*<pre><code>(.*?)</code></pre>', doc, re.S)
print(f"共 {len(blocks)} 塊 Lean 程式")

total = 0
for i, block in enumerate(blocks, 1):
    spans = re.findall(r'<span class="code-line[^"]*"(?:\s+tabindex="0")?(?:\s+data-tip="([^"]*)")?>(.*?)</span>', block, re.S)
    # 區塊內容應該完全由 code-line span 組成（不含裸文字行）
    rest = re.sub(r'<span class="code-line[^"]*"(?:\s+tabindex="0")?(?:\s+data-tip="[^"]*")?>.*?</span>', "", block, flags=re.S)
    if rest.strip():
        print(f"FAIL: 第 {i} 塊有未包起來的程式文字：{rest.strip()[:60]!r}")
        ok = False
    for tip, text in spans:
        text = html.unescape(text)
        if not text.strip():
            continue  # 空行不需解說
        total += 1
        if not tip or not html.unescape(tip).strip():
            print(f"FAIL: 第 {i} 塊這行沒有解說：{text.strip()[:60]!r}")
            ok = False
    print(f"  第 {i} 塊：{len(spans)} 行")

print(f"共 {total} 行程式有解說")
print("全部通過" if ok else "有問題，請修正")
sys.exit(0 if ok else 1)
