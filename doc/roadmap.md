# minimath 版本規劃 (Roadmap)

每個領域兩套公理體系；每一版都要 `./test.sh` 全綠（無 `sorry` / `admit` / 自訂 `axiom`）後才 commit。

| 版本 | 內容 | 狀態 |
|------|------|------|
| v0.1 | 初版：Hilbert 邏輯、群／環、有理數數列極限、Hilbert／Tarski 幾何骨架 | 完成 |
| v0.2 | 檔名改為體系名稱（`logic/Hilbert`、`algebra/Group`、`calculus/Cauchy`、`geometry/Hilbert`、`geometry/Tarski`）；修正 Lean 4.36 編譯錯誤；Hilbert 邏輯加入 Γ ⊢ φ、演繹定理、一致性；Cauchy 加入柯西序列、Heine ⇔ ε–δ 等價；各檔加入測試區段；`test.sh` | 完成 |
| v0.3 | `logic/NaturalDeduction.lean`：Gentzen 自然演繹（含 RAA）、可靠性、弱化、K／S／排中律／雙重否定等推導、一致性 | 完成 |
| v0.4 | `algebra/DivisionGroup.lean`：以「除法」為唯一原始操作的群公理（D1–D3），推出群公理，與傳統群互相轉換；證每個群滿足 Higman–Neumann 單一公理 | |
| v0.5 | `calculus/EpsilonDelta.lean`：ε–δ 極限、連續；極限的常數、恆等、加、負、減、唯一性；連續 ⇔ 極限 | |
| v0.6 | 微積分補完：ε–δ 的乘法極限與常數倍、多項式連續；數列極限的乘法；導數的加法法則 | |
| v0.7 | 幾何補完：Tarski 介於關係的傳遞性（Satz 3.5–3.6）與線段構造唯一性；Hilbert 幾何更多關聯／次序定理 | |
| v0.8 | 邏輯對照：Hilbert 系統的定理在自然演繹中皆可推導（Hilbert ⇒ ND）；ND 的直覺主義片段 ⇒ Hilbert | |
| v1.0 | 邏輯完備性：古典命題邏輯自然演繹的完備性（Kalmár 證法）；全部文件與 README 同步 | |

## 原則

- 只用 Lean 核心（不依賴 Mathlib），每個檔案獨立可編譯：`lean <file>`。
- 每個檔案末尾有 `測試` 區段（`example`）。
- 證不出來的定理不要留 `sorry`；改寫敘述或移到下一版，並在此記錄。
