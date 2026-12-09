namespace MiniCalculus

/- 有理數上的基本序工具（只依賴 Lean 核心的 Rat 引理） -/
theorem zero_lt_two_rat : (0 : Rat) < 2 :=
  Rat.natCast_pos.mpr (by decide)

theorem rat_two_eq : (2 : Rat) = 1 + 1 := by
  have h : ((2 : Nat) : Rat) = ((1 + 1 : Nat) : Rat) := by
    rw [show (2 : Nat) = 1 + 1 from rfl]
  rw [Rat.natCast_add] at h
  exact h

theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  rw [Rat.lt_iff_le_and_ne] at hab hbc
  rw [Rat.lt_iff_le_and_ne]
  refine ⟨Rat.le_trans hab.1 hbc.1, ?_⟩
  intro hac
  have hba : b ≤ a := by
    rw [← hac] at hbc
    exact hbc.1
  exact hab.2 (Rat.le_antisymm hab.1 hba)

theorem add_lt_add {a b c d : Rat} (hab : a < b) (hcd : c < d) :
    a + c < b + d :=
  rat_lt_trans (Rat.add_lt_add_right.mpr hab) (Rat.add_lt_add_left.mpr hcd)

theorem inv_two_add_inv_two : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
  have h2 : (2 : Rat) ≠ 0 := Rat.ne_of_gt zero_lt_two_rat
  calc (2 : Rat)⁻¹ + (2 : Rat)⁻¹
      = (2 : Rat)⁻¹ * 1 + (2 : Rat)⁻¹ * 1 := by rw [Rat.mul_one]
    _ = (2 : Rat)⁻¹ * (1 + 1) := (Rat.mul_add _ _ _).symm
    _ = (2 : Rat)⁻¹ * 2 := by rw [← rat_two_eq]
    _ = 1 := Rat.inv_mul_cancel 2 h2

theorem div_two_add_div_two (d : Rat) : d / 2 + d / 2 = d := by
  rw [Rat.div_def, ← Rat.mul_add, inv_two_add_inv_two, Rat.mul_one]

theorem div_two_pos {ε : Rat} (h : 0 < ε) : 0 < ε / 2 := by
  rw [Rat.div_def]
  exact Rat.mul_pos h (Rat.inv_pos.mpr zero_lt_two_rat)

theorem add_sub_add (a b c d : Rat) :
    (a - c) + (b - d) = (a + b) - (c + d) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
  ac_rfl

theorem add_add_add (a b c d : Rat) :
    (a + c) + (b + d) = (a + b) + (c + d) := by
  ac_rfl

theorem add_sub_rat (a b c : Rat) : (a + b) - c = a + (b - c) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  ac_rfl

theorem sub_self_half (d : Rat) : d - d / 2 = d / 2 := by
  have h : d / 2 + d / 2 = d := div_two_add_div_two d
  rw [← h]
  exact Rat.add_sub_cancel

theorem sub_half_eq_add_half {L M : Rat} :
    M - (M - L) / 2 = L + (M - L) / 2 := by
  have hM_eq : M = L + (M - L) := by
    rw [Rat.add_comm]
    exact (Rat.sub_add_cancel).symm
  calc M - (M - L) / 2
      = (L + (M - L)) - (M - L) / 2 :=
        congrArg (fun z => z - (M - L) / 2) hM_eq
    _ = L + ((M - L) - (M - L) / 2) := add_sub_rat _ _ _
    _ = L + (M - L) / 2 := by rw [sub_self_half]

theorem add_sub_self (a b : Rat) : (a + b) - a = b := by
  rw [Rat.add_comm a b, Rat.add_sub_cancel]

/- 數列的極限 -/
def Converges (s : Nat → Rat) (L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ N : Nat, ∀ n : Nat, N ≤ n → L - ε < s n ∧ s n < L + ε

theorem converges_const (c : Rat) : Converges (fun _ => c) c := by
  intro ε hε
  refine ⟨0, fun n _ => ⟨?_, ?_⟩⟩
  · rw [Rat.sub_lt_iff]
    have h : c + 0 < c + ε := Rat.add_lt_add_left.mpr hε
    rwa [Rat.add_zero] at h
  · have h : c + 0 < c + ε := Rat.add_lt_add_left.mpr hε
    rwa [Rat.add_zero] at h

theorem converges_unique_lt {s : Nat → Rat} {L M : Rat} (hLM : L < M)
    (hL : Converges s L) (hM : Converges s M) : False := by
  have hML : 0 < M - L := Rat.lt_iff_sub_pos.mp hLM
  have hε : 0 < (M - L) / 2 := div_two_pos hML
  obtain ⟨N1, hN1⟩ := hL ((M - L) / 2) hε
  obtain ⟨N2, hN2⟩ := hM ((M - L) / 2) hε
  have h1 := hN1 (Nat.max N1 N2) (Nat.le_max_left N1 N2)
  have h2 := hN2 (Nat.max N1 N2) (Nat.le_max_right N1 N2)
  have hlt : M - (M - L) / 2 < L + (M - L) / 2 := rat_lt_trans h2.1 h1.2
  rw [sub_half_eq_add_half] at hlt
  exact Rat.lt_irrefl hlt

theorem converges_unique {s : Nat → Rat} {L M : Rat}
    (hL : Converges s L) (hM : Converges s M) : L = M := by
  by_cases h : L = M
  · exact h
  · rcases Rat.le_total L M with hle | hle
    · have hlt : L < M := Rat.lt_iff_le_and_ne.mpr ⟨hle, h⟩
      exact (converges_unique_lt hlt hL hM).elim
    · have hlt : M < L := Rat.lt_iff_le_and_ne.mpr ⟨hle, fun hml => h hml.symm⟩
      exact (converges_unique_lt hlt hM hL).elim

theorem converges_add {s t : Nat → Rat} {L M : Rat}
    (hL : Converges s L) (hM : Converges t M) :
    Converges (fun n => s n + t n) (L + M) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := div_two_pos hε
  obtain ⟨N1, hN1⟩ := hL (ε / 2) hε2
  obtain ⟨N2, hN2⟩ := hM (ε / 2) hε2
  refine ⟨Nat.max N1 N2, fun n hn => ⟨?_, ?_⟩⟩
  · have a := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    have b := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    have hsum : (L - ε / 2) + (M - ε / 2) < s n + t n := add_lt_add a.1 b.1
    have heq : (L - ε / 2) + (M - ε / 2) = (L + M) - ε := by
      rw [add_sub_add, div_two_add_div_two]
    rw [heq] at hsum
    exact hsum
  · have a := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    have b := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    have hsum : s n + t n < (L + ε / 2) + (M + ε / 2) := add_lt_add a.2 b.2
    have heq : (L + ε / 2) + (M + ε / 2) = (L + M) + ε := by
      rw [add_add_add, div_two_add_div_two]
    rw [heq] at hsum
    exact hsum

/- 微分：以差商的極限定義導數 -/
def HasDerivAt (f : Rat → Rat) (x df : Rat) : Prop :=
  ∀ h : Nat → Rat, (∀ n, h n ≠ 0) → Converges h 0 →
    Converges (fun n => (f (x + h n) - f x) / h n) df

theorem deriv_const (c x : Rat) : HasDerivAt (fun _ => c) x 0 := by
  intro h _ _
  have hconst : (fun n => (c - c) / h n) = fun _ => (0 : Rat) := by
    funext n
    rw [Rat.sub_self, Rat.div_def, Rat.zero_mul]
  rw [hconst]
  exact converges_const 0

theorem deriv_id (x : Rat) : HasDerivAt (fun y => y) x 1 := by
  intro h hne _
  have hconst : (fun n => ((x + h n) - x) / h n) = fun _ => (1 : Rat) := by
    funext n
    rw [add_sub_self, Rat.div_def, Rat.mul_inv_cancel _ (hne n)]
  rw [hconst]
  exact converges_const 1

end MiniCalculus
