import calculus.Cauchy

/-!
# 測度論體系一：σ-代數與可數可加測度（Kolmogorov／Lebesgue）

**集合優先**的進路：先規定哪些集合「可測」（σ-代數），再給每個可測集合一個大小（測度）。

* 集合以 `α → Prop` 表示。
* σ-代數：含 ∅、對補集封閉、對可數聯集封閉。
* 有限測度 `μ : Set α → Rat`：μ ∅ = 0、非負、**可數可加**——
  兩兩不相交的可測集合序列，其測度的部分和收斂到聯集的測度
  （收斂沿用 `calculus/Cauchy.lean` 的 `Converges`）。

Lean 核心沒有實數，因此測度取值於 `Rat`，只處理有限測度。
-/

namespace SigmaAlgebra

open CauchyCalculus (Converges converges_unique)

/-! ### 集合 -/

def Set (α : Type) := α → Prop

variable {α : Type}

def empty : Set α := fun _ => False
def univ : Set α := fun _ => True
def compl (A : Set α) : Set α := fun a => ¬ A a
def union (A B : Set α) : Set α := fun a => A a ∨ B a
def inter (A B : Set α) : Set α := fun a => A a ∧ B a
def diff (A B : Set α) : Set α := fun a => A a ∧ ¬ B a
def iUnion (A : Nat → Set α) : Set α := fun a => ∃ n, A n a
def iInter (A : Nat → Set α) : Set α := fun a => ∀ n, A n a

def Subset (A B : Set α) : Prop := ∀ a, A a → B a
def Disjoint (A B : Set α) : Prop := ∀ a, ¬ (A a ∧ B a)
def PairwiseDisjoint (A : Nat → Set α) : Prop := ∀ i j, i ≠ j → Disjoint (A i) (A j)

theorem set_ext {A B : Set α} (h : ∀ a, A a ↔ B a) : A = B :=
  funext fun a => propext (h a)

/-- 兩個集合接上無窮多個 ∅ 形成的序列 -/
def seq2 (A B : Set α) : Nat → Set α
  | 0 => A
  | 1 => B
  | _ => empty

theorem iUnion_seq2 (A B : Set α) : iUnion (seq2 A B) = union A B := by
  apply set_ext
  intro a
  constructor
  · rintro ⟨n, h⟩
    match n, h with
    | 0, h => exact Or.inl h
    | 1, h => exact Or.inr h
    | _ + 2, h => exact h.elim
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

theorem seq2_disjoint {A B : Set α} (h : Disjoint A B) : PairwiseDisjoint (seq2 A B) := by
  intro i j hij a ⟨hi, hj⟩
  match i, j, hi, hj with
  | 0, 0, _, _ => exact hij rfl
  | 1, 1, _, _ => exact hij rfl
  | 0, 1, hi, hj => exact h a ⟨hi, hj⟩
  | 1, 0, hi, hj => exact h a ⟨hj, hi⟩
  | _ + 2, _, hi, _ => exact hi
  | _, _ + 2, _, hj => exact hj

/-! ### σ-代數 -/

structure SigmaAlg (α : Type) where
  Meas : Set α → Prop
  meas_empty : Meas empty
  meas_compl : ∀ A, Meas A → Meas (compl A)
  meas_iUnion : ∀ A : Nat → Set α, (∀ n, Meas (A n)) → Meas (iUnion A)

namespace SigmaAlg

variable (S : SigmaAlg α)

theorem meas_univ : S.Meas univ := by
  have h := S.meas_compl _ S.meas_empty
  have e : compl (empty : Set α) = univ := set_ext fun _ => ⟨fun _ => trivial, fun _ h => h⟩
  rwa [e] at h

theorem meas_seq2 {A B : Set α} (hA : S.Meas A) (hB : S.Meas B) : ∀ n, S.Meas (seq2 A B n)
  | 0 => hA
  | 1 => hB
  | _ + 2 => S.meas_empty

theorem meas_union {A B : Set α} (hA : S.Meas A) (hB : S.Meas B) : S.Meas (union A B) := by
  rw [← iUnion_seq2]
  exact S.meas_iUnion _ (S.meas_seq2 hA hB)

theorem meas_inter {A B : Set α} (hA : S.Meas A) (hB : S.Meas B) : S.Meas (inter A B) := by
  -- de Morgan：A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ
  have e : inter A B = compl (union (compl A) (compl B)) := by
    apply set_ext
    intro a
    constructor
    · rintro ⟨ha, hb⟩ (h | h)
      · exact h ha
      · exact h hb
    · intro h
      exact ⟨Classical.byContradiction fun ha => h (Or.inl ha),
        Classical.byContradiction fun hb => h (Or.inr hb)⟩
  rw [e]
  exact S.meas_compl _ (S.meas_union (S.meas_compl _ hA) (S.meas_compl _ hB))

theorem meas_diff {A B : Set α} (hA : S.Meas A) (hB : S.Meas B) : S.Meas (diff A B) := by
  have e : diff A B = inter A (compl B) := rfl
  rw [e]
  exact S.meas_inter hA (S.meas_compl _ hB)

theorem meas_iInter (A : Nat → Set α) (h : ∀ n, S.Meas (A n)) : S.Meas (iInter A) := by
  have e : iInter A = compl (iUnion fun n => compl (A n)) := by
    apply set_ext
    intro a
    constructor
    · rintro h ⟨n, hn⟩
      exact hn (h n)
    · intro h n
      exact Classical.byContradiction fun hn => h ⟨n, hn⟩
  rw [e]
  exact S.meas_compl _ (S.meas_iUnion _ fun n => S.meas_compl _ (h n))

/-- 冪集是 σ-代數 -/
def powerset (α : Type) : SigmaAlg α where
  Meas _ := True
  meas_empty := trivial
  meas_compl _ _ := trivial
  meas_iUnion _ _ := trivial

end SigmaAlg

/-! ### 部分和 -/

def psum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => psum f n + f n

/-- 最終為常數的數列收斂到該常數 -/
theorem converges_of_eventually {s : Nat → Rat} {c : Rat} (N : Nat)
    (h : ∀ n, N ≤ n → s n = c) : Converges s c := by
  intro ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [h n hn]
  constructor <;> grind

/-- 若 f i = 0（i ≥ 2），則 n ≥ 2 時部分和為 f 0 + f 1 -/
theorem psum_two {f : Nat → Rat} (h : ∀ i, 2 ≤ i → f i = 0) :
    ∀ n, 2 ≤ n → psum f n = f 0 + f 1 := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases h2 : n = 1
      · subst h2; simp [psum]; grind
      · have : 2 ≤ n := by omega
        rw [psum, ih this, h n this]
        grind

/-! ### 測度 -/

structure Measure (S : SigmaAlg α) where
  μ : Set α → Rat
  nonneg : ∀ A, S.Meas A → 0 ≤ μ A
  empty_zero : μ empty = 0
  countably_additive : ∀ A : Nat → Set α, (∀ n, S.Meas (A n)) → PairwiseDisjoint A →
    Converges (psum fun i => μ (A i)) (μ (iUnion A))

namespace Measure

variable {S : SigmaAlg α} (m : Measure S)

/-- 有限可加：不相交的 A、B 有 μ(A ∪ B) = μ A + μ B -/
theorem additive {A B : Set α} (hA : S.Meas A) (hB : S.Meas B) (hd : Disjoint A B) :
    m.μ (union A B) = m.μ A + m.μ B := by
  have h := m.countably_additive _ (S.meas_seq2 hA hB) (seq2_disjoint hd)
  rw [iUnion_seq2] at h
  have h2 : Converges (psum fun i => m.μ (seq2 A B i)) (m.μ A + m.μ B) := by
    apply converges_of_eventually 2
    intro n hn
    have := psum_two (f := fun i => m.μ (seq2 A B i)) (fun i hi => by
      match i, hi with
      | _ + 2, _ => exact m.empty_zero) n hn
    exact this
  exact converges_unique h h2

theorem union_diff_eq {A B : Set α} (h : Subset A B) : union A (diff B A) = B := by
  apply set_ext
  intro a
  constructor
  · rintro (ha | ⟨hb, _⟩)
    · exact h a ha
    · exact hb
  · intro hb
    by_cases ha : A a
    · exact Or.inl ha
    · exact Or.inr ⟨hb, ha⟩

theorem disjoint_diff (A B : Set α) : Disjoint A (diff B A) :=
  fun _ ⟨ha, _, hna⟩ => hna ha

/-- 差集公式：A ⊆ B ⟹ μ(B \ A) = μ B − μ A -/
theorem measure_diff {A B : Set α} (hA : S.Meas A) (hB : S.Meas B) (h : Subset A B) :
    m.μ (diff B A) = m.μ B - m.μ A := by
  have e := m.additive hA (S.meas_diff hB hA) (disjoint_diff A B)
  rw [union_diff_eq h] at e
  grind

/-- 單調性 -/
theorem mono {A B : Set α} (hA : S.Meas A) (hB : S.Meas B) (h : Subset A B) :
    m.μ A ≤ m.μ B := by
  have e := m.measure_diff hA hB h
  have := m.nonneg _ (S.meas_diff hB hA)
  grind

/-- 補集公式：μ Aᶜ = μ univ − μ A -/
theorem measure_compl {A : Set α} (hA : S.Meas A) : m.μ (compl A) = m.μ univ - m.μ A := by
  have e : compl A = diff univ A := set_ext fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  rw [e]
  exact m.measure_diff hA S.meas_univ (fun _ _ => trivial)

/-- 測度有上界 μ univ -/
theorem le_univ {A : Set α} (hA : S.Meas A) : m.μ A ≤ m.μ univ :=
  m.mono hA S.meas_univ (fun _ _ => trivial)

/-- 容斥原理：μ(A ∪ B) + μ(A ∩ B) = μ A + μ B -/
theorem inclusion_exclusion {A B : Set α} (hA : S.Meas A) (hB : S.Meas B) :
    m.μ (union A B) + m.μ (inter A B) = m.μ A + m.μ B := by
  -- A ∪ B = A ∪ (B \ A)，B = (A ∩ B) ∪ (B \ A)
  have e1 : union A B = union A (diff B A) := by
    apply set_ext
    intro a
    constructor
    · rintro (ha | hb)
      · exact Or.inl ha
      · by_cases ha : A a
        · exact Or.inl ha
        · exact Or.inr ⟨hb, ha⟩
    · rintro (ha | ⟨hb, _⟩)
      · exact Or.inl ha
      · exact Or.inr hb
  have e2 : B = union (inter A B) (diff B A) := by
    apply set_ext
    intro a
    constructor
    · intro hb
      by_cases ha : A a
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨hb, ha⟩
    · rintro (⟨_, hb⟩ | ⟨hb, _⟩) <;> exact hb
  have h1 := m.additive hA (S.meas_diff hB hA) (disjoint_diff A B)
  have h2 := m.additive (S.meas_inter hA hB) (S.meas_diff hB hA)
    (fun a ⟨⟨ha, _⟩, _, hna⟩ => hna ha)
  rw [← e1] at h1
  rw [← e2] at h2
  grind

/-- 次可加：μ(A ∪ B) ≤ μ A + μ B -/
theorem subadditive {A B : Set α} (hA : S.Meas A) (hB : S.Meas B) :
    m.μ (union A B) ≤ m.μ A + m.μ B := by
  have h := m.inclusion_exclusion hA hB
  have := m.nonneg _ (S.meas_inter hA hB)
  grind

end Measure

/-! ### 模型：Dirac 測度與零測度 -/

open Classical in
/-- Dirac 測度 δₓ：含 x 的集合測度為 1，否則為 0 -/
noncomputable def dirac (x : α) : Measure (SigmaAlg.powerset α) where
  μ A := if A x then 1 else 0
  nonneg A _ := by split <;> decide
  empty_zero := by simp [empty]
  countably_additive A _ hd := by
    by_cases hx : ∃ k, A k x
    · obtain ⟨k, hk⟩ := hx
      -- 只有第 k 個集合含 x
      have hf : ∀ i, (if A i x then (1 : Rat) else 0) = if i = k then 1 else 0 := by
        intro i
        by_cases hik : i = k
        · subst hik; simp [hk]
        · have : ¬ A i x := fun hi => hd i k hik x ⟨hi, hk⟩
          simp [this, hik]
      have hp : ∀ n, psum (fun i => if A i x then (1 : Rat) else 0) n =
          if k < n then 1 else 0 := by
        intro n
        induction n with
        | zero => simp [psum]
        | succ n ih =>
            rw [psum, ih, hf n]
            by_cases h1 : k < n
            · have h2 : k < n + 1 := by omega
              have h3 : n ≠ k := by omega
              simp [h1, h2, h3, Rat.add_zero]
            · by_cases h4 : n = k
              · subst h4; simp [Rat.zero_add]
              · have h5 : ¬ k < n + 1 := by omega
                simp [h1, h4, h5, Rat.add_zero]
      have hU : iUnion A x := ⟨k, hk⟩
      simp only [hU, if_true]
      apply converges_of_eventually (k + 1)
      intro n hn
      rw [hp n]
      simp [show k < n by omega]
    · have hU : ¬ iUnion A x := hx
      have h0 : ∀ n, psum (fun i => if A i x then (1 : Rat) else 0) n = 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
            have : ¬ A n x := fun h => hx ⟨n, h⟩
            simp [psum, ih, this, Rat.add_zero]
      simp only [hU, if_false]
      exact converges_of_eventually 0 (fun n _ => h0 n)

/-- 零測度 -/
def zeroMeasure (S : SigmaAlg α) : Measure S where
  μ _ := 0
  nonneg _ _ := by decide
  empty_zero := rfl
  countably_additive _ _ _ := by
    apply converges_of_eventually 0
    intro n _
    induction n with
    | zero => rfl
    | succ n ih => simp [psum, ih (Nat.zero_le _), Rat.add_zero]

/-! ### 測試 -/

example (x : Nat) : (dirac x).μ (fun n => n = x) = 1 := by simp [dirac]
example (x : Nat) : (dirac x).μ empty = 0 := (dirac x).empty_zero
example (A B : Set Nat) :
    (dirac 0).μ (union A B) + (dirac 0).μ (inter A B) = (dirac 0).μ A + (dirac 0).μ B :=
  (dirac 0).inclusion_exclusion trivial trivial
example (S : SigmaAlg Nat) (m : Measure S) (A : Set Nat) (hA : S.Meas A) :
    m.μ (compl A) = m.μ univ - m.μ A := m.measure_compl hA

end SigmaAlgebra
