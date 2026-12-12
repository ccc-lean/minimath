# minimath
A Set of Mini Math Framework. (Logic, Algebra, Geometry, Calculus, Measure)

每個領域各採用「兩套不同的公理化體系」，對照同一主題的不同基礎進路。

## 各領域的兩套體系

### 邏輯 (logic/)

數學背景與程式對照：[logic/README.md](logic/README.md)

| 體系 | 檔案 | 說明 |
|------|------|------|
| 1. Hilbert 式公理系統 | `logic/Hilbert.lean` | 命題變元 + K、S 公理與各連詞公理，唯一推理規則為 MP；證可靠性、演繹定理、一致性 |
| 2. Gentzen 自然演繹 | `logic/NaturalDeduction.lean` | 以引入／消去規則（∧I/E、∨I/E、→I/E、⊥E）與歸謬法 RAA 定義推導；證可靠性、弱化、排中律等推導、一致性 |

### 代數 (algebra/)

數學背景與程式對照：[algebra/README.md](algebra/README.md)

| 體系 | 檔案 | 說明 |
|------|------|------|
| 1. 傳統群公理 | `algebra/Group.lean` | 以乘法、么元、逆元三個原始操作與四條公理定義群（另附環的基本性質） |
| 2. 除法公理體系 | `algebra/DivisionGroup.lean` | 僅用一個原始操作「除法」與三條公理（D1–D3）定義群，推出傳統群公理並證兩種定義互相轉換；證每個群滿足 Higman–Neumann 單一公理 |

### 微積分 (calculus/)

數學背景與程式對照：[calculus/README.md](calculus/README.md)

| 體系 | 檔案 | 說明 |
|------|------|------|
| 1. ε–δ 極限（Weierstrass） | `calculus/EpsilonDelta.lean` | 以 ε–δ 語言定義極限、連續，證極限四則運算（加、減、乘、除）與唯一性、連續 ⇔ 極限，並與 Heine 定義對接 |
| 2. 序列式極限（Heine／柯西） | `calculus/Cauchy.lean` | 以收斂數列定義極限，證收斂數列必為柯西序列，並證 Heine 序列式極限與 ε–δ 極限等價；以數列定義導數 |

### 幾何 (geometry/)

數學背景與程式對照：[geometry/README.md](geometry/README.md)

| 體系 | 檔案 | 說明 |
|------|------|------|
| 1. Hilbert 公理系統 | `geometry/Hilbert.lean` | 點、直線為原始概念，含關聯、次序（含 Pasch）、線段與角的全等（含 SAS）、平行（Playfair）公理；證平行傳遞、等腰三角形底角相等等 |
| 2. Tarski 公理系統 | `geometry/Tarski.lean` | 僅「點」為原始概念，以三元介於與四元全等關係公理化（Szmielew–Tarski 版本）；證線段加法、減法、構造唯一性、介於關係的各種傳遞性（Satz 2.11–3.7），以及對稱點、中點基本性質與全等／介於的交互引理（Satz 7.8、2.9、4.2–4.18） |

### 測度論 (measure/)

數學背景與程式對照：[measure/README.md](measure/README.md)

| 體系 | 檔案 | 說明 |
|------|------|------|
| 1. σ-代數與可數可加測度 | `measure/SigmaAlgebra.lean` | 集合優先：σ-代數公理與可數可加的有限測度；證有限可加、單調、補集、容斥、次可加、上／下方連續；Dirac 測度模型 |
| 2. Daniell 積分 | `measure/Daniell.lean` | 積分優先：向量格上的正線性泛函加 Daniell 連續性；證線性、單調、格運算恆等式、絕對值估計、單調收斂定理 |

## 體系之間的對照與補充

| 檔案 | 內容 |
|------|------|
| `logic/Bridge.lean` | Hilbert 可證 ⇒ 自然演繹可推導；Hilbert 系統 ⇔ 直覺主義自然演繹（無 RAA） |
| `logic/Completeness.lean` | 古典自然演繹的完備性：`Derives Γ φ ↔ Entails Γ φ` |
| `algebra/DivisionGroup.lean` | 除法群 ⇄ 傳統群（`toGroup`／`ofGroup`，互為反向） |
| `measure/Bridge.lean` | Daniell 積分 ⇒ 可數可加測度（μ A := I(1_A)）；測度 ⇒ 簡單函數積分（與表示法無關、線性、單調） |
| `calculus/EpsilonDelta.lean` | `limit_iff_seqLimit`：Weierstrass ε–δ ⇔ Heine 序列式極限（證明在 `Cauchy.lean`） |

## 已知限制

- Higman–Neumann 單一公理只證了「群 ⇒ 公理成立」，反方向（單一公理推出群）未形式化。
- 幾何兩套體系省略連續性公理（Tarski 的 Dedekind 公理模式、Hilbert 的阿基米德／完備公理）；Hilbert 體系未含角的構造公理 III.4。
- Tarski 體系尚未證明畢氏定理；需要先完成中點存在性、正交／直角、角度、平行、線段算術與座標（SST 第 7–15 章）。目前進度見 [geometry/README.md](geometry/README.md)。
- 微積分建立在有理數 `Rat` 上（Lean 核心沒有實數），因此不談完備性。
- 測度取值於 `Rat`，只處理有限測度；Daniell 體系未做 Daniell–Stone 擴張（只在 L 內）。

版本歷程見 [doc/roadmap.md](doc/roadmap.md)。

## 測試

需要 Lean 4（`lean-toolchain` 指定 v4.36.0），不依賴 Mathlib，以 Lake 建置（`lake build`）。每個檔案末尾有 `測試` 區段的 `example`。

```bash
./test.sh
```

會以 `lake build` 逐一編譯所有模組，並檢查沒有 `sorry` / `admit` / 自訂 `axiom`。
