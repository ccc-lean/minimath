# minimath 版本規劃 (Roadmap)

每個領域兩套公理體系；每一版都要 `./test.sh` 全綠（無 `sorry` / `admit` / 自訂 `axiom`）後才 commit。

| 版本 | 內容 | 狀態 |
|------|------|------|
| v0.1 | 初版：Hilbert 邏輯、群／環、有理數數列極限、Hilbert／Tarski 幾何骨架 | 完成 |
| v0.2 | 檔名改為體系名稱（`logic/Hilbert`、`algebra/Group`、`calculus/Cauchy`、`geometry/Hilbert`、`geometry/Tarski`）；修正 Lean 4.36 編譯錯誤；Hilbert 邏輯加入 Γ ⊢ φ、演繹定理、一致性；Cauchy 加入柯西序列、Heine ⇔ ε–δ 等價；各檔加入測試區段；`test.sh` | 完成 |
| v0.3 | `logic/NaturalDeduction.lean`：Gentzen 自然演繹（含 RAA）、可靠性、弱化、K／S／排中律／雙重否定等推導、一致性 | 完成 |
| v0.4 | Lake 套件（`lakefile.toml`，檔案可互相 import）；`logic/Bridge.lean`：Hilbert ⇒ 自然演繹，且 Hilbert ⇔ 直覺主義自然演繹（無 RAA） | 完成 |
| v0.5 | `logic/Completeness.lean`：古典自然演繹的完備性（反駁式語意樹證法），`Derives Γ φ ↔ Entails Γ φ` | 完成 |
| v0.6 | `algebra/DivisionGroup.lean`：以「除法」為唯一原始操作的群公理（D1–D3），推出群公理，與傳統群互相轉換；證每個群滿足 Higman–Neumann 單一公理 | 完成（單一公理 ⇒ 群的反方向未形式化） |
| v0.7 | `calculus/EpsilonDelta.lean`：ε–δ 極限、連續；極限的常數、恆等、加、負、減、唯一性；連續 ⇔ 極限 | 完成 |
| v0.8 | 微積分補完：ε–δ 的乘法、倒數、除法極限（完整四則運算）、乘法連續、絕對值引理；數列極限的負號／減法；導數加法與負號法則；ε–δ ⇔ Heine 橋接（`limit_iff_seqLimit`） | 完成 |
| v0.9 | 幾何補完：修正 Tarski 公理（上維度原誤寫為 `A ≠ B` 使公理系統矛盾；五線段、歐幾里得公理改為 SST 標準形式）；Satz 2.11 線段加法、2.12 構造唯一性、3.5–3.7 介於傳遞性。Hilbert 幾何補上 Pasch 公理、III.1 線段截取、III.3 線段加法、角全等與 SAS；證線外有點、平行傳遞、等腰三角形底角相等 | 完成 |
| v1.0 | 全部文件與 README 同步（對照檔案、已知限制）、`test.sh` 全綠 | 完成 |
| v1.1 | 規劃第五個領域「測度論」(`measure/`)，兩套體系見下節 | 完成 |
| v1.2 | `measure/SigmaAlgebra.lean`：**集合優先**（Kolmogorov／Lebesgue）。集合 `α → Prop`、σ-代數公理（含 ∅、補集、可數聯集）；有限測度 `μ : Set α → Rat`，公理為 μ ∅ = 0、非負、可數可加（不相交序列的部分和收斂到聯集測度，用 `calculus/Cauchy` 的 `Converges`）。證：有限可加、單調、補集公式、容斥 μ(A∪B)+μ(A∩B)=μA+μB、有限次可加；模型：Dirac 測度 | 完成 |
| v1.3 | `measure/Daniell.lean`：**積分優先**（Daniell）。函數空間 `L ⊆ (α → Rat)` 為向量格（加、數乘、max、min 封閉），正線性泛函 `I`，Daniell 連續性（fₙ ↓ 0 逐點 ⇒ I fₙ → 0）。證：線性、單調、I(max f g)+I(min f g)=I f+I g、−I|f| ≤ I f ≤ I|f|、**單調收斂定理**（L 內）；模型：點估值、兩點和 | 完成 |
| v1.4 | `measure/Bridge.lean`：兩套體系的對應。由 Daniell 積分定義 μ A := I(1_A)（L 含 σ-代數所有指示函數時），以單調收斂定理證它是可數可加測度；點估值積分導出的就是 Dirac 測度。反之由測度定義簡單函數 Σcᵢ1_{Aᵢ} 的積分 Σcᵢμ(Aᵢ)，證與表示法無關、線性、單調 | 完成 |
| v1.5 | 測度論補完：σ-代數測度的下方連續性（遞增序列，經由不相交化）、上方連續性（遞減序列，經由補集） | 完成 |

## 測度論的兩套體系（v1.1 規劃）

| 體系 | 檔案 | 基礎進路 |
|------|------|----------|
| 1. σ-代數與可數可加測度（Kolmogorov／Lebesgue） | `measure/SigmaAlgebra.lean` | 先有「可測集合」與「集合的大小」，積分之後由簡單函數逼近定義 |
| 2. Daniell 積分 | `measure/Daniell.lean` | 先有「函數的積分」（向量格上的正線性泛函 + 單調連續性），集合的測度由指示函數的積分導出 |

兩者在 v1.4 由 `measure/Bridge.lean` 對接（Daniell–Stone 定理的有限／簡化版）。

限制：Lean 核心沒有實數，測度取值於 `Rat`，只處理**有限測度**（不含 ∞）；可數可加以有理數部分和的收斂表達。

## 原則

- 只用 Lean 核心（不依賴 Mathlib），以 `lake build` 編譯；跨體系的對照放在獨立檔案（如 `logic/Bridge.lean`）。
- 每個檔案末尾有 `測試` 區段（`example`）。
- 證不出來的定理不要留 `sorry`；改寫敘述或移到下一版，並在此記錄。

## v1.0 之後可做

- Higman–Neumann 單一公理 ⇒ 群（需要很長的等式推導）。
- 幾何：Hilbert 的角構造公理 III.4、三角形全等定理（SAS／ASA／SSS）；Tarski 的中點、垂線（Satz 7–8）。
- 幾何往畢氏定理的後續路線：Tarski 中點存在性（Satz 8.22）→ 正交與直角（SST 第 8 章）→ 角度與平行（第 11–12 章）→ 線段算術與有序體（第 13–14 章）→ 長度、座標與畢氏定理（第 15 章）。目前已完成對稱點、線段減法、中點基本性質，以及 Satz 4.2、4.3、4.5、4.6、4.13、4.16–4.18。
- 邏輯：Hilbert 系統加上雙重否定公理後的古典完備性。
- 測度論：可數次可加、Daniell–Stone 擴張（由 L 生成 σ-代數）、簡單函數積分構成 Daniell 空間、無窮測度。
