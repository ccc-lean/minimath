# `algebra/`：群、除法群與環

本目錄收錄 minimath 中以等式公理刻畫基本代數結構的 Lean 4 程式碼，全部只使用 Lean 核心，不依賴 Mathlib。內容分為兩條互相對照的主線：

- `algebra/Group.lean` 採用傳統的**乘法群**觀點：把乘法、么元與逆元列為基本資料，並直接列出結合律、么元律與逆元律。
- `algebra/DivisionGroup.lean` 採用只含一個二元運算 `div` 的**除法群**觀點：以三條公理代替傳統群公理，再從 `div` 推導么元、逆元與乘法。

兩套體系並非重複表述同一份程式碼，而是從不同角度呈現「群」。前者直接暴露群公理，後者則展示如何用單一形式的除法運算重新編碼整個群理論，並在兩者之間建立互逆轉換。`Group.lean` 另外收錄一個補充體系 `Ring`，用於刻畫帶單位元的環。

## 檔案導覽

- `algebra/Group.lean`
  - `GroupAlgebra.Group`：傳統乘法群。
  - `GroupAlgebra.Ring`：加法交換群、乘法么半群及分配律所構成的環。
- `algebra/DivisionGroup.lean`
  - 匯入 `algebra/Group.lean`。
  - `DivisionGroup.DivGroup`：只以 `div` 為原始操作的群。
  - 提供 `toGroup`、`ofGroup`，並證明每個群都滿足 Higman–Neumann 單一公理（反方向未形式化）。

## 體系一：傳統乘法群

### 數學背景與公理

群的抽象公理化始於 Cayley（1854），在 19 世紀末由 Dyck、Weber 等人整理成今日的形式。原始碼以么元、乘法、逆元與四條公理定義群；就數學內容而言，這是標準的群公理化：載體上的每個元素都有唯一的逆元，而乘法具有么半群結構。

`GroupAlgebra.Group` 的資料包括：

- 載體 `Carrier : Type`。
- 二元運算 `mul : Carrier → Carrier → Carrier`。
- 么元 `one : Carrier`。
- 逆元 `inv : Carrier → Carrier`。

各欄位分別表示以下數學等式，其中等式對所有相關元素成立：

1. **結合律**：`mul_assoc` 表示
   \[
   (ab)c=a(bc).
   \]

2. **左么元律**：`one_mul` 表示
   \[
   1a=a.
   \]

3. **右么元律**：`mul_one` 表示
   \[
   a1=a.
   \]

4. **左逆元律**：`inv_mul` 表示
   \[
   a^{-1}a=1.
   \]

5. **右逆元律**：`mul_inv` 表示
   \[
   aa^{-1}=1.
   \]

原始碼把逆元唯一性、雙重逆元、左右消去律及反序公式都視為可推出的定理，而不是額外公理。

### 主要定理與證明想法

- **么元唯一性**：若某元素 $`e`$ 滿足 $`ea=a`$ 對所有 $`a`$ 成立，則令 $`a=1`$ ，再使用右么元律，可得 $`e1=1`$ ，因此 $`e=1`$ 。
- **逆元唯一性**：若 $`ab=1`$ ，則由 $`a^{-1}a=1`$ 和結合律，
  \[
  b=1b=(a^{-1}a)b=a^{-1}(ab)=a^{-1}1=a^{-1}.
  \]
- **雙重逆元**：把 $`a^{-1}a=1`$ 套用逆元唯一性，即得 $`(a^{-1})^{-1}=a`$ 。
- **消去律**：從 $`ab=ac`$ 出發，左乘 $`a^{-1}`$ ；從 $`ba=ca`$ 出發，右乘 $`a^{-1}`$ ，即可消去共同的因子。
- **反序公式**：先證明
  \[
  ab\,b^{-1}a^{-1}=1,
  \]
  再以逆元唯一性得出
  \[
  (ab)^{-1}=b^{-1}a^{-1}.
  \]

### 數學 ↔ 程式對照表

| 數學概念/定理 | Lean 名稱 | 檔案 |
|---|---|---|
| 群結構 | `GroupAlgebra.Group` | `algebra/Group.lean` |
| 載體 | `GroupAlgebra.Group.Carrier` | `algebra/Group.lean` |
| 乘法 | `GroupAlgebra.Group.mul` | `algebra/Group.lean` |
| 么元 | `GroupAlgebra.Group.one` | `algebra/Group.lean` |
| 逆元 | `GroupAlgebra.Group.inv` | `algebra/Group.lean` |
| 結合律 | `GroupAlgebra.Group.mul_assoc` | `algebra/Group.lean` |
| 左么元律 | `GroupAlgebra.Group.one_mul` | `algebra/Group.lean` |
| 右么元律 | `GroupAlgebra.Group.mul_one` | `algebra/Group.lean` |
| 左逆元律 | `GroupAlgebra.Group.inv_mul` | `algebra/Group.lean` |
| 右逆元律 | `GroupAlgebra.Group.mul_inv` | `algebra/Group.lean` |
| 么元唯一性 | `GroupAlgebra.one_unique` | `algebra/Group.lean` |
| 逆元唯一性 | `GroupAlgebra.inv_unique` | `algebra/Group.lean` |
| 雙重逆元 | `GroupAlgebra.inv_inv` | `algebra/Group.lean` |
| 左消去律 | `GroupAlgebra.left_cancel` | `algebra/Group.lean` |
| 右消去律 | `GroupAlgebra.right_cancel` | `algebra/Group.lean` |
| 反序公式 | `GroupAlgebra.mul_inv_rev` | `algebra/Group.lean` |

### 設計取捨

- 群被直接定義為含有運算與公理的 `structure`，而非依賴外部類別階層，因此每條等式都能在結構欄位中清楚看見。
- 逆元唯一性與消去律不列為公理，避免把可由既有等式推出的內容重複假設。
- `one_unique` 只要求左么元性質，是因為結構本身已有右么元律；兩者結合便足以確定同一個么元。
- 結構只描述群本身，尚未引入同態、子群、商群或自由群等概念。

## 體系二：只以除法為原始操作的群

### 數學背景與公理

`DivisionGroup.lean` 把除法解讀為

\[
a/b=a\cdot b^{-1},
\]

但公理化時不先假定乘法、么元或逆元存在。原始碼明確將最後的恆等式歸於 **Higman–Neumann（1952）單一公理**。

`DivisionGroup.DivGroup` 的原始資料只有載體與二元運算

\[
\operatorname{div}:G\times G\to G.
\]

其餘內容由三條等式公理給出：

1. **D1：所有自除結果相同**  
   `div_self_eq` 表示
   \[
   x/x=y/y.
   \]
   因此可以將共同值記為么元 $`1`$ 。

2. **D2：么元可從右側消去**  
   `div_e` 表示
   \[
   x/(x/x)=x.
   \]
   配合 D1，這就是 $`x/1=x`$ 。

3. **D3：共同右除數可消去**  
   `div_div_div` 表示
   \[
   (x/z)/(y/z)=x/y.
   \]

由 D1–D3，原始碼定義

\[
1:=a/a,\qquad y^{-1}:=1/y,\qquad x\cdot y:=x/y^{-1}.
\]

如此便可重建傳統群的么元、逆元、乘法與全部群公理。

### 主要定理與證明想法

- **么元與右除法**：由 D1 得到 $`x/x=1`$ ，再由 D2 得到 $`x/1=x`$ 。
- **反序除法**：將 D3 用於 $`x=b,y=a,z=b`$ ，可得
  \[
  1/(a/b)=b/a.
  \]
- **雙重逆元**：因為 $`y^{-1}=1/y`$ ，而 $`1/(a/b)=b/a`$ ，所以
  \[
  (y^{-1})^{-1}=1/(1/y)=y.
  \]
- **關鍵除法恆等式**：`div_div_eq` 證明
  \[
  x/(b/y)=(x/y^{-1})/b.
  \]
  證明中先由 D3 消去共同的右因數，再把 $`1/y`$ 展開成逆元。
- **乘法結合律**：`mul_assoc` 以傳統群乘法展開目標，然後利用反序公式與 `div_div_eq` 重新排列括號；這是從除法公理重建傳統群公理的核心步驟。
- **轉換為傳統群**：`toGroup` 把推導出的乘法、么元與逆元組裝成 `GroupAlgebra.Group`。
- **由傳統群建立除法群**：`ofGroup` 定義
  \[
  a/b:=a\cdot b^{-1},
  \]
  並直接驗證 D1–D3。
- **互逆性**：`ofGroup_toGroup_div` 證明先群、後除法群不會改變 `div`；另外三個定理分別證明反方向轉換保留乘法、么元與逆元。
- **Higman–Neumann 恆等式**：先由
  \[
  (x/x)/y=y^{-1},\qquad (x/x)/x=x^{-1},
  \]
  再以 D3 消去共同的 $`z`$ ，把內層商化為 $`y^{-1}/x^{-1}`$ 。最後使用 `div_div_eq` 與雙重逆元得到目標 $`y`$ 。
- **整數減法模型**：`intDivGroup` 取
  \[
  a/b:=a-b.
  \]
  此時 D1 是 $`x-x=0`$ ，D2 是 $`x-(x-x)=x`$ ，D3 是 $`(x-z)-(y-z)=x-y`$ ；由推導出的乘法即為整數加法。

### 數學 ↔ 程式對照表

| 數學概念/定理 | Lean 名稱 | 檔案 |
|---|---|---|
| 除法群結構 | `DivisionGroup.DivGroup` | `algebra/DivisionGroup.lean` |
| 載體 | `DivisionGroup.DivGroup.Carrier` | `algebra/DivisionGroup.lean` |
| 原始除法運算 | `DivisionGroup.DivGroup.div` | `algebra/DivisionGroup.lean` |
| D1：自除結果相同 | `DivisionGroup.DivGroup.div_self_eq` | `algebra/DivisionGroup.lean` |
| D2：右除么元 | `DivisionGroup.DivGroup.div_e` | `algebra/DivisionGroup.lean` |
| D3：消去共同右因數 | `DivisionGroup.DivGroup.div_div_div` | `algebra/DivisionGroup.lean` |
| 推導出的么元 | `DivisionGroup.one` | `algebra/DivisionGroup.lean` |
| 推導出的逆元 | `DivisionGroup.inv` | `algebra/DivisionGroup.lean` |
| 推導出的乘法 | `DivisionGroup.mul` | `algebra/DivisionGroup.lean` |
| $`x/x=1`$ | `DivisionGroup.div_self` | `algebra/DivisionGroup.lean` |
| $`x/1=x`$ | `DivisionGroup.div_one` | `algebra/DivisionGroup.lean` |
| $`1/(a/b)=b/a`$ | `DivisionGroup.one_div_div` | `algebra/DivisionGroup.lean` |
| 雙重逆元 | `DivisionGroup.inv_inv` | `algebra/DivisionGroup.lean` |
| $`x/y=x\cdot y^{-1}`$ | `DivisionGroup.div_eq_mul_inv` | `algebra/DivisionGroup.lean` |
| 除法重排恆等式 | `DivisionGroup.div_div_eq` | `algebra/DivisionGroup.lean` |
| 推導出的乘法結合律 | `DivisionGroup.mul_assoc` | `algebra/DivisionGroup.lean` |
| 推導出的左么元律 | `DivisionGroup.one_mul` | `algebra/DivisionGroup.lean` |
| 么元的逆元 | `DivisionGroup.inv_one` | `algebra/DivisionGroup.lean` |
| 推導出的右么元律 | `DivisionGroup.mul_one` | `algebra/DivisionGroup.lean` |
| 推導出的左逆元律 | `DivisionGroup.inv_mul` | `algebra/DivisionGroup.lean` |
| 推導出的右逆元律 | `DivisionGroup.mul_inv` | `algebra/DivisionGroup.lean` |
| 除法群轉為傳統群 | `DivisionGroup.toGroup` | `algebra/DivisionGroup.lean` |
| 群中么元的逆元 | `DivisionGroup.group_inv_one` | `algebra/DivisionGroup.lean` |
| 傳統群轉為除法群 | `DivisionGroup.ofGroup` | `algebra/DivisionGroup.lean` |
| 轉換保留除法 | `DivisionGroup.ofGroup_toGroup_div` | `algebra/DivisionGroup.lean` |
| 轉換保留乘法 | `DivisionGroup.toGroup_ofGroup_mul` | `algebra/DivisionGroup.lean` |
| 轉換保留么元 | `DivisionGroup.toGroup_ofGroup_one` | `algebra/DivisionGroup.lean` |
| 轉換保留逆元 | `DivisionGroup.toGroup_ofGroup_inv` | `algebra/DivisionGroup.lean` |
| Higman–Neumann 恆等式 | `DivisionGroup.higman_neumann` | `algebra/DivisionGroup.lean` |
| 群中的 Higman–Neumann 恆等式 | `DivisionGroup.group_higman_neumann` | `algebra/DivisionGroup.lean` |
| 整數減法模型 | `DivisionGroup.intDivGroup` | `algebra/DivisionGroup.lean` |

### 設計取捨

- 原始介面只有 `div`，使 D1–D3 成為唯一需要檢查的公理；么元、逆元和乘法均由定義產生。
- D3 直接編碼共同右除數的消去性，這是傳統群公理在除法語言中的強烈對應。
- `one` 的定義需要從載體選出一個元素，因此推導區段要求 `Inhabited G.Carrier`，並以 `default` 作為 $`a/a`$ 中的 $`a`$ 。
- `div` 本身沒有被假定具有結合律；需要的是 D1–D3 所帶來的不同結構。
- `ofGroup` 與 `toGroup` 保留具體運算值，而不是只主張兩種結構在型別層面上「相同」。
- 整數減法提供容易核對的具體模型：推導出的么元是 $`0`$ ，逆元是 $`-a`$ ，乘法是加法。

## 兩套群體系的對照

| 數學問題 | 傳統群 | 除法群 |
|---|---|---|
| 基本運算 | $`a\cdot b`$ | $`a/b`$ |
| 么元 | `GroupAlgebra.Group.one` | `DivisionGroup.one` |
| 逆元 | `GroupAlgebra.Group.inv` | `DivisionGroup.inv` |
| 群公理 | 結合律、么元律、雙側逆元律 | D1、D2、D3 |
| 從本体系取得另一体系 | `DivisionGroup.ofGroup` | `DivisionGroup.toGroup` |
| 轉換後保留的資料 | 乘法、么元、逆元 | `div` |

這種對照顯示，兩套公理化在本目錄中可互相重建。它也讓 Higman–Neumann 恆等式可以直接用 D1–D3 表述，而不先引入傳統群的乘法符號。

## 補充體系：環

### 數學背景與公理

環的公理化由 Fraenkel（1914）與 Noether（1920 年代）奠定。原始碼把 `Ring` 註解為「加法交換群、乘法么半群與分配律」；數學上採用的是帶乘法單位元的標準環公理化。

`GroupAlgebra.Ring` 的資料包括加法、乘法、零元、乘法單位元與加法負元，並要求：

- 加法結合律、交換律及零元律。
- 加法逆元律。
- 乘法結合律。
- 乘法單位元的左右律。
- 左右分配律。

程式碼只把 `zero_add` 與 `add_neg` 分別列為基本等式；`a+0=a` 與 `(-a)+a=0` 可由交換律推出，因此沒有重複列為公理。

### 主要定理與證明想法

- `neg_add` 以加法交換律把 `(-a)+a=0` 改寫成 `a+(-a)=0`。
- `add_left_cancel` 在等式兩側加上 $`(-a)`$ ，再利用結合律把括號移到適當位置。
- `neg_unique` 證明若 $`a+b=0`$ ，則 $`b=-a`$ 。
- `neg_neg` 由負元唯一性推出。
- `mul_zero` 使用分配律得到 $`a0=a(0+0)=a0+0`$ ，再以加法消去律推出 $`a0=0`$ 。
- `zero_mul` 對右分配律作完全類似的推導。
- `mul_neg`、`neg_mul` 說明負號可移過乘法。
- `neg_mul_neg` 結合兩種負號公式與雙重負元，得出
  \[
  (-a)(-b)=ab.
  \]

### 數學 ↔ 程式對照表

| 數學概念/定理 | Lean 名稱 | 檔案 |
|---|---|---|
| 環結構 | `GroupAlgebra.Ring` | `algebra/Group.lean` |
| 載體 | `GroupAlgebra.Ring.Carrier` | `algebra/Group.lean` |
| 加法 | `GroupAlgebra.Ring.add` | `algebra/Group.lean` |
| 乘法 | `GroupAlgebra.Ring.mul` | `algebra/Group.lean` |
| 加法零元 | `GroupAlgebra.Ring.zero` | `algebra/Group.lean` |
| 乘法單位元 | `GroupAlgebra.Ring.one` | `algebra/Group.lean` |
| 加法負元 | `GroupAlgebra.Ring.neg` | `algebra/Group.lean` |
| 加法結合律 | `GroupAlgebra.Ring.add_assoc` | `algebra/Group.lean` |
| 加法交換律 | `GroupAlgebra.Ring.add_comm` | `algebra/Group.lean` |
| 零元律 | `GroupAlgebra.Ring.zero_add` | `algebra/Group.lean` |
| 加法逆元律 | `GroupAlgebra.Ring.add_neg` | `algebra/Group.lean` |
| 乘法結合律 | `GroupAlgebra.Ring.mul_assoc` | `algebra/Group.lean` |
| 左單位元律 | `GroupAlgebra.Ring.one_mul` | `algebra/Group.lean` |
| 右單位元律 | `GroupAlgebra.Ring.mul_one` | `algebra/Group.lean` |
| 左分配律 | `GroupAlgebra.Ring.left_distrib` | `algebra/Group.lean` |
| 右分配律 | `GroupAlgebra.Ring.right_distrib` | `algebra/Group.lean` |
| 反向加法零元 | `GroupAlgebra.neg_add` | `algebra/Group.lean` |
| 加法消去律 | `GroupAlgebra.add_left_cancel` | `algebra/Group.lean` |
| 負元唯一性 | `GroupAlgebra.neg_unique` | `algebra/Group.lean` |
| 雙重負元 | `GroupAlgebra.neg_neg` | `algebra/Group.lean` |
| 乘法吸收零元 | `GroupAlgebra.mul_zero` | `algebra/Group.lean` |
| 零元吸收乘法 | `GroupAlgebra.zero_mul` | `algebra/Group.lean` |
| 乘法分配負號 | `GroupAlgebra.mul_neg` | `algebra/Group.lean` |
| 乘法分配負號 | `GroupAlgebra.neg_mul` | `algebra/Group.lean` |
| 雙負號乘積 | `GroupAlgebra.neg_mul_neg` | `algebra/Group.lean` |

### 設計取捨

- `mul_zero`、`zero_mul`、雙重負元及負號與乘法的公式都留作定理，以便展示它們如何由分配律、交換律與消去律推出。
- 結構沒有要求 $`0\ne1`$ ，因此也涵蓋零環。
- 結構沒有要求乘法交換，因此涵蓋一般環而非僅交換環。
- `Ring` 是 `Group.lean` 中的獨立補充結構；原始碼尚未把它接到群、除法群或同態理論上。

## 已知限制

原始碼註解沒有以 `TODO` 或其他方式標示未完成部分。就目前實作可確認的邊界如下：

- Higman–Neumann 區段證明的是「每個除法群、因而每個群，都滿足該單一公理」；目前沒有在 Lean 中證明其逆向蘊含，即尚未證明只採用此等式便足以重建 D1–D3 或傳統群。
- `DivGroup` 本身不包含非空性資料；推導么元與傳統群時必須另外提供 `Inhabited` 實例。
- 兩種群體系尚未加入同態、嵌入、子群、商群或自由群等結構。
- `Ring` 尚未提供整數、多項式等具體模型，也尚未與 `Group` 或 `DivGroup` 建立轉換。
- 目前的具體除法模型只有整數減法 `intDivGroup`。

## 編譯與測試

在含有 `lakefile` 與 `test.sh` 的 minimath 根目錄執行：

```sh
lake build
./test.sh
```

`lake build` 負責編譯 Lean 原始碼；`./test.sh` 負責執行專案測試。