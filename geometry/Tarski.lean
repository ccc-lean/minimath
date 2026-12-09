namespace TarskiGeometry

/-!
Tarski 幾何公理系統（平面版本）

原始概念（primitive notions）只有「點」，以及兩個關係：
  * `Bet A B C`：B 介於 A 與 C 之間（三元介於關係）
  * `Cong A B C D`：線段 AB 與線段 CD 全等（四元全等關係）

直線、共線等概念皆由此定義，不列為原始概念。
此處採用 Szmielew–Tarski 的公理版本（參見
Schwabhäuser–Szmielew–Tarski《Metamathematische Methoden in der Geometrie》）。
-/

structure Plane where
  P : Type

  /- 原始關係 -/
  Bet : P → P → P → Prop
  Cong : P → P → P → P → Prop

  /- 公理 1：全等的自反性（對稱式） -/
  cong_pseudo_refl : ∀ A B : P, Cong A B B A

  /- 公理 2：全等的內傳遞性 -/
  cong_inner_trans : ∀ A B C D E F : P,
    Cong A B C D → Cong A B E F → Cong C D E F

  /- 公理 3：全等的同一性（退化線段） -/
  cong_id : ∀ A B C : P, Cong A B C C → A = B

  /- 公理 4：線段建構公理 -/
  seg_construction : ∀ A B C D : P,
    ∃ E : P, Bet A B E ∧ Cong B E C D

  /- 公理 5：五線段公理 -/
  five_segment : ∀ A B C D A' B' C' D' : P, A ≠ B →
    Bet A B C → Bet A' B' C' →
    Cong A B A' B' → Cong B C B' C' → Cong A D A' D' → Cong B D B' D' →
    Cong C D C' D'

  /- 公理 6：介於的同一性 -/
  bet_id : ∀ A B : P, Bet A B A → A = B

  /- 公理 7：內 Pasch 公理 -/
  inner_pasch : ∀ A B C M Q : P,
    Bet A M C → Bet B Q C → ∃ X : P, Bet M X B ∧ Bet Q X A

  /- 公理 8：下維度公理（存在三個不共線的點） -/
  lower_dimension : ∃ A B C : P,
    ¬ (Bet A B C ∨ Bet B C A ∨ Bet C A B)

  /- 公理 9：上維度公理（平面性） -/
  upper_dimension : ∀ A B C M Q : P, M ≠ Q →
    Cong A M A Q → Cong B M B Q → Cong C M C Q →
    Bet A B C ∨ Bet B C A ∨ Bet C A B

  /- 公理 10：歐幾里得公理（Tarski 形式的平行公理） -/
  euclid : ∀ A B C D T : P,
    Bet A D T → Bet B D C → A ≠ D →
    ∃ X Y : P, Bet A B X ∧ Bet A C Y ∧ Bet X T Y

  /- 註：連續性公理（Dedekind 型）在初階版本中為公理模式，此處省略，
     與 Hilbert.lean 省略阿基米德／完備性公理的處理相同。 -/

/- 共線：A、B、C 中有一點介於其餘兩點之間 -/
def Col (G : Plane) (A B C : G.P) : Prop :=
  G.Bet A B C ∨ G.Bet B C A ∨ G.Bet C A B

theorem lower_dimension' (G : Plane) : ∃ A B C : G.P, ¬ Col G A B C := by
  obtain ⟨A, B, C, h⟩ := G.lower_dimension
  exact ⟨A, B, C, h⟩

theorem upper_dimension' (G : Plane) {A B C M Q : G.P} (hMQ : M ≠ Q) :
    G.Cong A M A Q → G.Cong B M B Q → G.Cong C M C Q → Col G A B C := by
  intro h1 h2 h3
  exact G.upper_dimension A B C M Q hMQ h1 h2 h3

/-! ### 全等的基本性質 -/

theorem cong_trivial (G : Plane) (A B : G.P) : G.Cong A B A B :=
  G.cong_inner_trans B A A B A B (G.cong_pseudo_refl B A) (G.cong_pseudo_refl B A)

theorem cong_symm (G : Plane) {A B C D : G.P} (h : G.Cong A B C D) : G.Cong C D A B :=
  G.cong_inner_trans A B C D A B h (cong_trivial G A B)

theorem cong_trans (G : Plane) {A B C D E F : G.P}
    (h1 : G.Cong A B C D) (h2 : G.Cong C D E F) : G.Cong A B E F :=
  G.cong_inner_trans C D A B E F (cong_symm G h1) h2

theorem cong_swap_left (G : Plane) {A B C D : G.P} (h : G.Cong A B C D) : G.Cong B A C D :=
  cong_trans G (G.cong_pseudo_refl B A) h

theorem cong_swap_right (G : Plane) {A B C D : G.P} (h : G.Cong A B C D) : G.Cong A B D C :=
  cong_symm G (cong_swap_left G (cong_symm G h))

theorem cong_swap_both (G : Plane) {A B C D : G.P} (h : G.Cong A B C D) : G.Cong B A D C :=
  cong_swap_right G (cong_swap_left G h)

theorem cong_refl (G : Plane) (A B : G.P) : G.Cong A B A B :=
  cong_trivial G A B

/-- Satz 2.8：零線段皆全等 -/
theorem cong_diag (G : Plane) (A B : G.P) : G.Cong A A B B := by
  obtain ⟨E, _, hE⟩ := G.seg_construction B A B B
  have hAE : A = E := G.cong_id A E B hE
  rw [← hAE] at hE
  exact hE

/-! ### 介於的基本性質 -/

/-- Satz 3.1：B 介於 A 與 B 之間 -/
theorem bet_trivial_right (G : Plane) (A B : G.P) : G.Bet A B B := by
  obtain ⟨E, hE, hCong⟩ := G.seg_construction A B B B
  have hBE : B = E := G.cong_id B E B hCong
  subst hBE
  exact hE

/-- Satz 3.2：介於的對稱性 -/
theorem bet_symm (G : Plane) {A B C : G.P} (h : G.Bet A B C) : G.Bet C B A := by
  obtain ⟨X, hX1, hX2⟩ :=
    G.inner_pasch A B C B C h (bet_trivial_right G B C)
  have hX : B = X := G.bet_id B X hX1
  rw [← hX] at hX2
  exact hX2

/-- Satz 3.1 的另一半 -/
theorem bet_trivial_left (G : Plane) (A B : G.P) : G.Bet A A B :=
  bet_symm G (bet_trivial_right G B A)

/-- Satz 3.4：兩個介於關係的相容性 -/
theorem bet_eq_of_bet (G : Plane) {A B C : G.P}
    (h1 : G.Bet A B C) (h2 : G.Bet B A C) : A = B := by
  obtain ⟨X, hX1, hX2⟩ := G.inner_pasch A B C B A h1 h2
  have e1 : B = X := G.bet_id B X hX1
  have e2 : A = X := G.bet_id A X hX2
  exact e2.trans e1.symm

theorem bet_id' (G : Plane) (A B : G.P) : G.Bet A B A → A = B :=
  G.bet_id A B

/-- Satz 3.3：若 B 介於 A 與 C 之間且 A = C，則 A = B -/
theorem bet_eq_ends (G : Plane) {A B C : G.P} (h : G.Bet A B C) (hAC : A = C) : A = B := by
  subst hAC
  exact G.bet_id A B (bet_symm G h)

/-! ### 共線的基本性質 -/

theorem col_of_bet (G : Plane) {A B C : G.P} (h : G.Bet A B C) : Col G A B C :=
  Or.inl h

theorem col_perm_231 (G : Plane) {A B C : G.P} (h : Col G A B C) : Col G B C A := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem col_perm_312 (G : Plane) {A B C : G.P} (h : Col G A B C) : Col G C A B :=
  col_perm_231 G (col_perm_231 G h)

theorem col_perm_213 (G : Plane) {A B C : G.P} (h : Col G A B C) : Col G B A C := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr (bet_symm G h))
  · exact Or.inr (Or.inl (bet_symm G h))
  · exact Or.inl (bet_symm G h)

theorem col_perm_132 (G : Plane) {A B C : G.P} (h : Col G A B C) : Col G A C B :=
  col_perm_213 G (col_perm_312 G h)

theorem col_perm_321 (G : Plane) {A B C : G.P} (h : Col G A B C) : Col G C B A :=
  col_perm_213 G (col_perm_231 G h)

/-! ### 線段的加法與構造唯一性（Satz 2.11、2.12） -/

/-- Satz 2.11：線段加法 -/
theorem seg_add (G : Plane) {A B C A' B' C' : G.P}
    (h1 : G.Bet A B C) (h2 : G.Bet A' B' C')
    (h3 : G.Cong A B A' B') (h4 : G.Cong B C B' C') : G.Cong A C A' C' := by
  by_cases hAB : A = B
  · subst hAB
    have hA' : A' = B' := G.cong_id A' B' A (cong_symm G h3)
    subst hA'
    exact h4
  · have h := G.five_segment A B C A A' B' C' A' hAB h1 h2 h3 h4
      (cong_diag G A A') (cong_swap_both G h3)
    exact cong_swap_both G h

/-- Satz 2.12：在射線上截取定長線段，結果唯一 -/
theorem seg_construction_unique (G : Plane) {Q A B C X Y : G.P} (hQA : Q ≠ A)
    (h1 : G.Bet Q A X) (h2 : G.Cong A X B C)
    (h3 : G.Bet Q A Y) (h4 : G.Cong A Y B C) : X = Y := by
  have hXY : G.Cong A X A Y := cong_trans G h2 (cong_symm G h4)
  have hQXY : G.Cong Q X Q Y := seg_add G h1 h3 (cong_refl G Q A) hXY
  have h := G.five_segment Q A X X Q A X Y hQA h1 h1 (cong_refl G Q A) (cong_refl G A X) hQXY hXY
  -- h : Cong X X X Y
  exact G.cong_id X Y X (cong_symm G h)

/-! ### 介於關係的傳遞性（Satz 3.5–3.7） -/

/-- Satz 3.5a -/
theorem bet_inner_trans (G : Plane) {A B C D : G.P}
    (h1 : G.Bet A B D) (h2 : G.Bet B C D) : G.Bet A B C := by
  obtain ⟨X, hX1, hX2⟩ := G.inner_pasch A B D B C h1 h2
  have e : B = X := G.bet_id B X hX1
  rw [← e] at hX2
  exact bet_symm G hX2

/-- Satz 3.6a -/
theorem bet_inner_trans' (G : Plane) {A B C D : G.P}
    (h1 : G.Bet A B C) (h2 : G.Bet A C D) : G.Bet B C D :=
  bet_symm G (bet_inner_trans G (bet_symm G h2) (bet_symm G h1))

/-- Satz 3.7a：外傳遞性 -/
theorem bet_outer_trans (G : Plane) {A B C D : G.P}
    (h1 : G.Bet A B C) (h2 : G.Bet B C D) (hBC : B ≠ C) : G.Bet A C D := by
  obtain ⟨X, hX1, hX2⟩ := G.seg_construction A C C D
  have hBCX : G.Bet B C X := bet_inner_trans' G h1 hX1
  have e : X = D := seg_construction_unique G hBC hBCX hX2 h2 (cong_refl G C D)
  rw [← e]
  exact hX1

/-- Satz 3.7b -/
theorem bet_outer_trans' (G : Plane) {A B C D : G.P}
    (h1 : G.Bet A B C) (h2 : G.Bet B C D) (hBC : B ≠ C) : G.Bet A B D :=
  bet_symm G (bet_outer_trans G (bet_symm G h2) (bet_symm G h1) (fun h => hBC h.symm))

/-- Satz 3.5b -/
theorem bet_trans_left (G : Plane) {A B C D : G.P}
    (h1 : G.Bet A B D) (h2 : G.Bet B C D) : G.Bet A C D := by
  have hABC := bet_inner_trans G h1 h2
  by_cases hBC : B = C
  · rw [← hBC]; exact h1
  · exact bet_outer_trans G hABC h2 hBC

/-- Satz 3.6b -/
theorem bet_trans_right (G : Plane) {A B C D : G.P}
    (h1 : G.Bet A B C) (h2 : G.Bet A C D) : G.Bet A B D := by
  have hBCD := bet_inner_trans' G h1 h2
  by_cases hBC : B = C
  · rw [hBC]; exact h2
  · exact bet_outer_trans' G h1 hBCD hBC

/-! ### 測試 -/

example (G : Plane) (A B : G.P) : G.Bet A A B := bet_trivial_left G A B
example (G : Plane) (A B C : G.P) (h : G.Bet A B C) : G.Bet C B A := bet_symm G h
example (G : Plane) (A B C D : G.P) (h : G.Cong A B C D) : G.Cong B A D C := cong_swap_both G h
example (G : Plane) (A B : G.P) : G.Cong A A B B := cong_diag G A B
example (G : Plane) (A B C : G.P) (h : Col G A B C) : Col G C B A := col_perm_321 G h
example (G : Plane) : ∃ A B C : G.P, ¬ Col G A B C := lower_dimension' G

example (G : Plane) (A B C D : G.P) (h1 : G.Bet A B D) (h2 : G.Bet B C D) : G.Bet A C D :=
  bet_trans_left G h1 h2
example (G : Plane) (A B C D : G.P) (h1 : G.Bet A B C) (h2 : G.Bet A C D) : G.Bet A B D :=
  bet_trans_right G h1 h2

end TarskiGeometry
