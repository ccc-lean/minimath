namespace HilbertGeometry

structure Plane where
  P : Type
  L : Type
  Inc : P → L → Prop

  /- 公理 I：關聯公理 (Incidence) -/
  inc_exists : ∀ A B : P, A ≠ B → ∃ l : L, Inc A l ∧ Inc B l
  inc_unique : ∀ (A B : P) (l m : L), A ≠ B →
    Inc A l → Inc B l → Inc A m → Inc B m → l = m
  line_has_two : ∀ l : L, ∃ A B : P, A ≠ B ∧ Inc A l ∧ Inc B l
  exists_noncollinear : ∃ A B C : P, ∀ l : L, ¬ (Inc A l ∧ Inc B l ∧ Inc C l)

  /- 公理 II：次序公理 (Order / Betweenness) -/
  Btw : P → P → P → Prop
  bt_symm : ∀ A B C, Btw A B C → Btw C B A
  bt_ne_left : ∀ A B C, Btw A B C → A ≠ B
  bt_ne_ends : ∀ A B C, Btw A B C → A ≠ C
  bt_ne_right : ∀ A B C, Btw A B C → B ≠ C
  bt_not_left : ∀ A B C, Btw A B C → ¬ Btw B A C
  bt_not_right : ∀ A B C, Btw A B C → ¬ Btw B C A
  bt_exists : ∀ A C, A ≠ C → ∃ B, Btw A B C
  bt_collinear : ∀ A B C, Btw A B C → ∃ l : L, Inc A l ∧ Inc B l ∧ Inc C l

  /- 公理 III：全等公理 (Congruence) -/
  Cong : P → P → P → P → Prop
  cong_refl : ∀ A B, Cong A B A B
  cong_symm : ∀ A B C D, Cong A B C D → Cong C D A B
  cong_trans : ∀ A B C D E F, Cong A B C D → Cong C D E F → Cong A B E F
  cong_swap_left : ∀ A B C D, Cong A B C D → Cong B A C D
  cong_swap_right : ∀ A B C D, Cong A B C D → Cong A B D C

  /- 公理 IV：平行公理 (Playfair) -/
  playfair : ∀ (A : P) (l : L), ¬ Inc A l →
    ∃ m : L, (Inc A m ∧ ∀ B : P, ¬ (Inc B l ∧ Inc B m)) ∧
      ∀ m' : L, (Inc A m' ∧ ∀ B : P, ¬ (Inc B l ∧ Inc B m')) → m' = m

def Collinear (G : Plane) (A B C : G.P) : Prop :=
  ∃ l : G.L, G.Inc A l ∧ G.Inc B l ∧ G.Inc C l

def Parallel (G : Plane) (l m : G.L) : Prop :=
  ∀ A : G.P, ¬ (G.Inc A l ∧ G.Inc A m)

theorem inter_unique (G : Plane) {l m : G.L} (hne : l ≠ m)
    {A B : G.P} (hAl : G.Inc A l) (hAm : G.Inc A m)
    (hBl : G.Inc B l) (hBm : G.Inc B m) : A = B := by
  by_cases hAB : A = B
  · exact hAB
  · exact absurd (G.inc_unique A B l m hAB hAl hBl hAm hBm) hne

theorem line_unique (G : Plane) {A B : G.P} (hAB : A ≠ B)
    {l m : G.L} (hAl : G.Inc A l) (hBl : G.Inc B l)
    (hAm : G.Inc A m) (hBm : G.Inc B m) : l = m :=
  G.inc_unique A B l m hAB hAl hBl hAm hBm

theorem collinear_symm12 (G : Plane) {A B C : G.P}
    (h : Collinear G A B C) : Collinear G B A C := by
  obtain ⟨l, hA, hB, hC⟩ := h
  exact ⟨l, hB, hA, hC⟩

theorem bt_ne_left' (G : Plane) {A B C : G.P} (h : G.Btw A B C) : B ≠ A :=
  (G.bt_ne_left A B C h).symm

theorem bt_ne_right' (G : Plane) {A B C : G.P} (h : G.Btw A B C) : C ≠ B :=
  (G.bt_ne_right A B C h).symm

theorem bt_asymm (G : Plane) {A B C : G.P} (h : G.Btw A B C) :
    ¬ G.Btw A C B := by
  intro h2
  exact G.bt_not_right A B C h (G.bt_symm A C B h2)

theorem bt_irrefl (G : Plane) (A B : G.P) : ¬ G.Btw A A B := by
  intro h
  exact G.bt_ne_left A A B h rfl

theorem bt_exists_ne (G : Plane) {A C : G.P} (h : A ≠ C) :
    ∃ B : G.P, G.Btw A B C ∧ B ≠ A ∧ B ≠ C := by
  obtain ⟨B, hB⟩ := G.bt_exists A C h
  exact ⟨B, hB, bt_ne_left' G hB, G.bt_ne_right A B C hB⟩

theorem cong_swap_both (G : Plane) {A B C D : G.P}
    (h : G.Cong A B C D) : G.Cong B A D C :=
  G.cong_swap_right B A C D (G.cong_swap_left A B C D h)

theorem cong_refl' (G : Plane) (A B : G.P) : G.Cong A B B A :=
  G.cong_swap_right A B A B (G.cong_refl A B)

theorem not_parallel_self (G : Plane) (l : G.L) : ¬ Parallel G l l := by
  obtain ⟨A, _B, _hAB, hAl, _hBl⟩ := G.line_has_two l
  intro hp
  exact hp A ⟨hAl, hAl⟩

theorem parallel_symm (G : Plane) {l m : G.L}
    (h : Parallel G l m) : Parallel G m l := by
  intro A hA
  exact h A ⟨hA.2, hA.1⟩

theorem parallel_unique (G : Plane) {A : G.P} {l m n : G.L}
    (hA : ¬ G.Inc A l)
    (hm : G.Inc A m) (hmp : Parallel G l m)
    (hn : G.Inc A n) (hnp : Parallel G l n) : m = n := by
  obtain ⟨m₀, ⟨_hm₀, hpar₀⟩, huniq⟩ := G.playfair A l hA
  have h1 : m = m₀ := huniq m ⟨hm, hmp⟩
  have h2 : n = m₀ := huniq n ⟨hn, hnp⟩
  exact h1.trans h2.symm

theorem parallel_exists (G : Plane) {A : G.P} {l : G.L}
    (hA : ¬ G.Inc A l) : ∃ m : G.L, G.Inc A m ∧ Parallel G l m := by
  obtain ⟨m, hm, _⟩ := G.playfair A l hA
  obtain ⟨hinc, hpar⟩ := hm
  exact ⟨m, hinc, hpar⟩

theorem bt_collinear' (G : Plane) {A B C : G.P} (h : G.Btw A B C) :
    Collinear G A B C :=
  G.bt_collinear A B C h

theorem collinear_swap23 (G : Plane) {A B C : G.P}
    (h : Collinear G A B C) : Collinear G A C B := by
  obtain ⟨l, hA, hB, hC⟩ := h
  exact ⟨l, hA, hC, hB⟩

theorem collinear_swap13 (G : Plane) {A B C : G.P}
    (h : Collinear G A B C) : Collinear G C B A := by
  obtain ⟨l, hA, hB, hC⟩ := h
  exact ⟨l, hC, hB, hA⟩

theorem bt_collinear_perm (G : Plane) {A B C : G.P} (h : G.Btw A B C) :
    Collinear G B A C ∧ Collinear G C B A ∧ Collinear G A C B := by
  have hc := G.bt_collinear A B C h
  exact ⟨collinear_symm12 G hc, collinear_swap13 G hc, collinear_swap23 G hc⟩

theorem bt_on_line (G : Plane) {A B C : G.P} (h : G.Btw A B C) {l : G.L}
    (hAl : G.Inc A l) (hBl : G.Inc B l) : G.Inc C l := by
  obtain ⟨m, hAm, hBm, hCm⟩ := G.bt_collinear A B C h
  have hAB : A ≠ B := G.bt_ne_left A B C h
  have hlm : l = m := G.inc_unique A B l m hAB hAl hBl hAm hBm
  rw [hlm]
  exact hCm

/-! ### 測試 -/

example (G : Plane) (A B C : G.P) (h : G.Btw A B C) : ¬ G.Btw B A C := G.bt_not_left A B C h
example (G : Plane) (A B C : G.P) (h : G.Btw A B C) : ¬ G.Btw A C B := bt_asymm G h
example (G : Plane) (A B C : G.P) (h : G.Btw A B C) : Collinear G C B A :=
  (bt_collinear_perm G h).2.1
example (G : Plane) (l : G.L) : ¬ Parallel G l l := not_parallel_self G l
example (G : Plane) (A B : G.P) : G.Cong A B B A := cong_refl' G A B

end HilbertGeometry
