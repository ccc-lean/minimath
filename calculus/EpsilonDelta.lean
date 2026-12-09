import calculus.Cauchy

/-!
# ε–δ 極限（Weierstrass）

以 ε–δ 語言定義函數 `Rat → Rat` 的極限與連續，證極限的四則運算（加、負、減）、
唯一性，以及「連續 ⟺ 極限值等於函數值」。

為避免絕對值，以 `Near a r x`（`a - r < x < a + r`）表示 |x - a| < r。
有理數上的輔助引理沿用 `calculus/Cauchy.lean`。
-/

namespace EpsilonDelta

open CauchyCalculus

/-! ### 鄰域與 min -/

def Near (a r x : Rat) : Prop := a - r < x ∧ x < a + r

def rmin (a b : Rat) : Rat := if a ≤ b then a else b

theorem rmin_le_left (a b : Rat) : rmin a b ≤ a := by
  unfold rmin
  split
  · exact Rat.le_refl
  · next h => exact Rat.le_of_lt (Rat.not_le.mp h)

theorem rmin_le_right (a b : Rat) : rmin a b ≤ b := by
  unfold rmin
  split
  · next h => exact h
  · exact Rat.le_refl

theorem rmin_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < rmin a b := by
  unfold rmin
  split
  · exact ha
  · exact hb

theorem near_self {a ε : Rat} (hε : 0 < ε) : Near a ε a := by
  have h : a + 0 < a + ε := Rat.add_lt_add_left.mpr hε
  rw [Rat.add_zero] at h
  exact ⟨Rat.sub_lt_iff.mpr h, h⟩

theorem near_mono_le {a δ η x : Rat} (h : δ ≤ η) (hx : Near a δ x) : Near a η x := by
  have h1 : a - η ≤ a - δ := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    exact Rat.add_le_add_left.mpr (Rat.neg_le_neg h)
  have h2 : a + δ ≤ a + η := Rat.add_le_add_left.mpr h
  exact ⟨Std.lt_of_le_of_lt h1 hx.1, Std.lt_of_lt_of_le hx.2 h2⟩

theorem near_add {L M ε u w : Rat} (hu : Near L (ε / 2) u) (hw : Near M (ε / 2) w) :
    Near (L + M) ε (u + w) := by
  constructor
  · have hsum : (L - ε / 2) + (M - ε / 2) < u + w := add_lt_add hu.1 hw.1
    rwa [add_sub_add, div_two_add_div_two] at hsum
  · have hsum : u + w < (L + ε / 2) + (M + ε / 2) := add_lt_add hu.2 hw.2
    rwa [add_add_add, div_two_add_div_two] at hsum

theorem near_neg {L ε u : Rat} (hu : Near L ε u) : Near (-L) ε (-u) := by
  constructor
  · have h : -(L + ε) < -u := Rat.neg_lt_neg hu.2
    rwa [Rat.neg_add, ← Rat.sub_eq_add_neg] at h
  · have h : -u < -(L - ε) := Rat.neg_lt_neg hu.1
    rwa [Rat.neg_sub, Rat.sub_eq_add_neg, Rat.add_comm] at h

/-- 同一點不可能同時在 L、M（L < M）的 (M-L)/2 鄰域內 -/
theorem near_near_false {L M y : Rat} (hLM : L < M)
    (hL : Near L ((M - L) / 2) y) (hM : Near M ((M - L) / 2) y) : False := by
  have hlt : M - (M - L) / 2 < L + (M - L) / 2 := rat_lt_trans hM.1 hL.2
  rw [sub_half_eq_add_half] at hlt
  exact Rat.lt_irrefl hlt

/-! ### 定義 -/

def Limit (f : Rat → Rat) (a L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ x, x ≠ a → Near a δ x → Near L ε (f x)

def Continuous (f : Rat → Rat) (a : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ x, Near a δ x → Near (f a) ε (f x)

/-! ### 極限的基本性質 -/

theorem limit_const (c a : Rat) : Limit (fun _ => c) a c :=
  fun _ hε => ⟨1, by decide, fun _ _ _ => near_self hε⟩

theorem limit_id (a : Rat) : Limit (fun x => x) a a :=
  fun ε hε => ⟨ε, hε, fun _ _ hx => hx⟩

theorem limit_add {f g : Rat → Rat} {a L M : Rat} (hf : Limit f a L) (hg : Limit g a M) :
    Limit (fun x => f x + g x) a (L + M) := by
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf (ε / 2) (div_two_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hg (ε / 2) (div_two_pos hε)
  refine ⟨rmin δ1 δ2, rmin_pos hδ1 hδ2, fun x hxa hx => ?_⟩
  exact near_add (h1 x hxa (near_mono_le (rmin_le_left _ _) hx))
    (h2 x hxa (near_mono_le (rmin_le_right _ _) hx))

theorem limit_neg {f : Rat → Rat} {a L : Rat} (hf : Limit f a L) :
    Limit (fun x => -f x) a (-L) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  exact ⟨δ, hδ, fun x hxa hx => near_neg (h x hxa hx)⟩

theorem limit_sub {f g : Rat → Rat} {a L M : Rat} (hf : Limit f a L) (hg : Limit g a M) :
    Limit (fun x => f x - g x) a (L - M) := by
  have h := limit_add hf (limit_neg hg)
  have e : (fun x => f x - g x) = (fun x => f x + -g x) := by
    funext x; rw [Rat.sub_eq_add_neg]
  rw [e, Rat.sub_eq_add_neg]
  exact h

/-- 極限唯一：取 x = a + δ/2 作為共同的見證點 -/
theorem limit_unique_lt {f : Rat → Rat} {a L M : Rat} (hLM : L < M)
    (hL : Limit f a L) (hM : Limit f a M) : False := by
  have hε : 0 < (M - L) / 2 := div_two_pos ((Rat.lt_iff_sub_pos L M).mp hLM)
  obtain ⟨δ1, hδ1, h1⟩ := hL _ hε
  obtain ⟨δ2, hδ2, h2⟩ := hM _ hε
  let δ := rmin δ1 δ2
  have hδ : 0 < δ := rmin_pos hδ1 hδ2
  have hδ2' : 0 < δ / 2 := div_two_pos hδ
  let x := a + δ / 2
  have hxa : x ≠ a := by
    intro h
    have h' : a + 0 < a + δ / 2 := Rat.add_lt_add_left.mpr hδ2'
    rw [Rat.add_zero] at h'
    have e : a + δ / 2 = a := h
    rw [e] at h'
    exact Rat.lt_irrefl h'
  have hx : Near a δ x := by
    constructor
    · have h3 : a - δ < a := by
        rw [Rat.sub_lt_iff]
        have : a + 0 < a + δ := Rat.add_lt_add_left.mpr hδ
        rwa [Rat.add_zero] at this
      have h4 : a < a + δ / 2 := by
        have : a + 0 < a + δ / 2 := Rat.add_lt_add_left.mpr hδ2'
        rwa [Rat.add_zero] at this
      exact rat_lt_trans h3 h4
    · apply Rat.add_lt_add_left.mpr
      have h5 : δ / 2 + 0 < δ / 2 + δ / 2 := Rat.add_lt_add_left.mpr hδ2'
      rwa [Rat.add_zero, div_two_add_div_two] at h5
  exact near_near_false hLM (h1 x hxa (near_mono_le (rmin_le_left _ _) hx))
    (h2 x hxa (near_mono_le (rmin_le_right _ _) hx))

theorem limit_unique {f : Rat → Rat} {a L M : Rat}
    (hL : Limit f a L) (hM : Limit f a M) : L = M := by
  by_cases h : L = M
  · exact h
  · rcases Rat.le_total (a := L) (b := M) with hle | hle
    · exact (limit_unique_lt (Rat.lt_iff_le_and_ne.mpr ⟨hle, h⟩) hL hM).elim
    · exact (limit_unique_lt (Rat.lt_iff_le_and_ne.mpr ⟨hle, fun e => h e.symm⟩) hM hL).elim

/-! ### 連續 -/

theorem continuous_iff_limit {f : Rat → Rat} {a : Rat} :
    Continuous f a ↔ Limit f a (f a) := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hx⟩ := h ε hε
    exact ⟨δ, hδ, fun x _ hn => hx x hn⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hx⟩ := h ε hε
    refine ⟨δ, hδ, fun x hn => ?_⟩
    by_cases hxa : x = a
    · rw [hxa]; exact near_self hε
    · exact hx x hxa hn

theorem continuous_const (c a : Rat) : Continuous (fun _ => c) a :=
  continuous_iff_limit.mpr (limit_const c a)

theorem continuous_id (a : Rat) : Continuous (fun x => x) a :=
  continuous_iff_limit.mpr (limit_id a)

theorem continuous_add {f g : Rat → Rat} {a : Rat} (hf : Continuous f a) (hg : Continuous g a) :
    Continuous (fun x => f x + g x) a :=
  continuous_iff_limit.mpr (limit_add (continuous_iff_limit.mp hf) (continuous_iff_limit.mp hg))

theorem continuous_neg {f : Rat → Rat} {a : Rat} (hf : Continuous f a) :
    Continuous (fun x => -f x) a :=
  continuous_iff_limit.mpr (limit_neg (continuous_iff_limit.mp hf))

theorem continuous_sub {f g : Rat → Rat} {a : Rat} (hf : Continuous f a) (hg : Continuous g a) :
    Continuous (fun x => f x - g x) a :=
  continuous_iff_limit.mpr (limit_sub (continuous_iff_limit.mp hf) (continuous_iff_limit.mp hg))

/-! ### 測試 -/

example : Limit (fun x => x + 3) 2 (2 + 3) := limit_add (limit_id 2) (limit_const 3 2)
example : Limit (fun x => x - x) 1 (1 - 1) := limit_sub (limit_id 1) (limit_id 1)
example (L : Rat) (h : Limit (fun _ => (4 : Rat)) 0 L) : L = 4 :=
  limit_unique h (limit_const 4 0)
example : Continuous (fun x => x + 1) 5 := continuous_add (continuous_id 5) (continuous_const 1 5)
example : Continuous (fun x => -x) 0 := continuous_neg (continuous_id 0)

end EpsilonDelta
