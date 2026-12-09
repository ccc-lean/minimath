# minimath
A Set of Mini Math Framework. (Logic, Algebra, Geometry, Calculus)

每個領域各採用「兩套不同的公理化體系」，對照同一主題的不同基礎進路。

## 各領域的兩套體系

### 邏輯 (logic/)
| 體系 | 檔案 | 說明 |
|------|------|------|
| 1. Hilbert 式公理系統 | `logic/Hilbert.lean` | 命題變元 + K、S 公理與各連詞公理，唯一推理規則為 MP；證可靠性、演繹定理、一致性 |
| 2. Gentzen 自然演繹 | `logic/NaturalDeduction.lean` | 以引入／消去規則（∧I/E、∨I/E、→I/E、⊥E）定義證明，並證與語意的一致性 |

### 代數 (algebra/)
| 體系 | 檔案 | 說明 |
|------|------|------|
| 1. 傳統群公理 | `algebra/Group.lean` | 以乘法、么元、逆元三個原始操作與四條公理定義群（另附環的基本性質） |
| 2. 除法公理體系 | `algebra/DivisionGroup.lean` | 僅用一個原始操作「除法」與三條公理（D1–D3）定義群，推出傳統群公理並證兩種定義互相轉換；證每個群滿足 Higman–Neumann 單一公理 |

### 微積分 (calculus/)
| 體系 | 檔案 | 說明 |
|------|------|------|
| 1. ε–δ 極限（Weierstrass） | `calculus/EpsilonDelta.lean` | 以 ε–δ 語言定義極限、連續，證極限四則運算（加、減、乘、除）與唯一性、連續 ⇔ 極限，並與 Heine 定義對接 |
| 2. 序列式極限（Heine／柯西） | `calculus/Cauchy.lean` | 以收斂數列定義極限，證收斂數列必為柯西序列，並證 Heine 序列式極限與 ε–δ 極限等價；以數列定義導數 |

### 幾何 (geometry/)
| 體系 | 檔案 | 說明 |
|------|------|------|
| 1. Hilbert 公理系統 | `geometry/Hilbert.lean` | 點、直線為原始概念，含關聯、次序（含 Pasch）、線段與角的全等（含 SAS）、平行（Playfair）公理；證平行傳遞、等腰三角形底角相等等 |
| 2. Tarski 公理系統 | `geometry/Tarski.lean` | 僅「點」為原始概念，以三元介於與四元全等關係公理化（Szmielew–Tarski 版本）；證線段加法、構造唯一性、介於關係的各種傳遞性（Satz 2.11–3.7） |

## 測試

需要 Lean 4（`lean-toolchain` 指定 v4.36.0），不依賴 Mathlib。每個檔案末尾有 `測試` 區段的 `example`。

```bash
./test.sh
```

會逐一編譯所有 `.lean` 檔，並檢查沒有 `sorry` / `admit` / 自訂 `axiom`。
