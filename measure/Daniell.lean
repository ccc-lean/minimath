import calculus.Cauchy

/-!
# 測度論體系二：Daniell 積分

**積分優先**的進路：不先談可測集合，而是直接公理化「函數的積分」。

* `L`：一族「可積」的基本函數 `α → Rat`，構成向量格（對加法、數乘、max、min 封閉）。
* `I : (α → Rat) → Rat`：L 上的正線性泛函。
* **Daniell 條件**：L 中逐點遞減趨於 0 的序列 fₙ，其積分 I fₙ → 0。

集合的測度之後由指示函數的積分導出（見 `measure/Bridge.lean`）。
-/

namespace Daniell

open CauchyCalculus (Converges converges_unique converges_sub converges_const)

def fmax (f g : α → Rat) : α → Rat := fun x => if f x ≤ g x then g x else f x
def fmin (f g : α → Rat) : α → Rat := fun x => if f x ≤ g x then f x else g x

structure DaniellSpace (α : Type) where
  L : (α → Rat) → Prop
  zero_mem : L (fun _ => 0)
  add_mem : ∀ {f g}, L f → L g → L (fun x => f x + g x)
  smul_mem : ∀ (c : Rat) {f}, L f → L (fun x => c * f x)
  max_mem : ∀ {f g}, L f → L g → L (fmax f g)
  min_mem : ∀ {f g}, L f → L g → L (fmin f g)
  I : (α → Rat) → Rat
  I_add : ∀ {f g}, L f → L g → I (fun x => f x + g x) = I f + I g
  I_smul : ∀ (c : Rat) {f}, L f → I (fun x => c * f x) = c * I f
  I_nonneg : ∀ {f}, L f → (∀ x, 0 ≤ f x) → 0 ≤ I f
  daniell : ∀ F : Nat → α → Rat, (∀ n, L (F n)) →
    (∀ n x, F (n + 1) x ≤ F n x) → (∀ x, Converges (fun n => F n x) 0) →
    Converges (fun n => I (F n)) 0

namespace DaniellSpace

variable {α : Type} (D : DaniellSpace α)

/-! ### 線性 -/

theorem I_zero : D.I (fun _ => 0) = 0 := by
  have h := D.I_smul 0 D.zero_mem
  have e : (fun (x : α) => (0 : Rat) * (fun _ => (0 : Rat)) x) = fun _ => 0 := by
    funext x; exact Rat.zero_mul 0
  rw [e, Rat.zero_mul] at h
  exact h

theorem neg_mem {f : α → Rat} (hf : D.L f) : D.L (fun x => -f x) := by
  have h := D.smul_mem (-1) hf
  have e : (fun x => (-1 : Rat) * f x) = fun x => -f x := by funext x; grind
  rwa [e] at h

theorem I_neg {f : α → Rat} (hf : D.L f) : D.I (fun x => -f x) = -D.I f := by
  have h := D.I_smul (-1) hf
  have e : (fun x => (-1 : Rat) * f x) = fun x => -f x := by funext x; grind
  rw [e] at h
  rw [h]; grind

theorem sub_mem {f g : α → Rat} (hf : D.L f) (hg : D.L g) : D.L (fun x => f x - g x) := by
  have h := D.add_mem hf (D.neg_mem hg)
  have e : (fun x => f x + -g x) = fun x => f x - g x := by funext x; grind
  rwa [e] at h

theorem I_sub {f g : α → Rat} (hf : D.L f) (hg : D.L g) :
    D.I (fun x => f x - g x) = D.I f - D.I g := by
  have h := D.I_add hf (D.neg_mem hg)
  have e : (fun x => f x + -g x) = fun x => f x - g x := by funext x; grind
  rw [e, D.I_neg hg] at h
  rw [h]; grind

/-! ### 單調性與格運算 -/

theorem mono {f g : α → Rat} (hf : D.L f) (hg : D.L g) (h : ∀ x, f x ≤ g x) :
    D.I f ≤ D.I g := by
  have := D.I_nonneg (D.sub_mem hg hf) (fun x => by have := h x; grind)
  rw [D.I_sub hg hf] at this
  grind

theorem max_add_min (f g : α → Rat) :
    (fun x => fmax f g x + fmin f g x) = fun x => f x + g x := by
  funext x
  unfold fmax fmin
  split <;> grind

/-- I(max f g) + I(min f g) = I f + I g -/
theorem I_max_add_min {f g : α → Rat} (hf : D.L f) (hg : D.L g) :
    D.I (fmax f g) + D.I (fmin f g) = D.I f + D.I g := by
  rw [← D.I_add (D.max_mem hf hg) (D.min_mem hf hg), ← D.I_add hf hg, max_add_min]

/-- 絕對值 |f| = max f (−f) -/
def fabs (f : α → Rat) : α → Rat := fmax f (fun x => -f x)

theorem abs_mem {f : α → Rat} (hf : D.L f) : D.L (fabs f) := D.max_mem hf (D.neg_mem hf)

/-- 積分的絕對值估計：−I|f| ≤ I f ≤ I|f| -/
theorem I_abs_bound {f : α → Rat} (hf : D.L f) :
    -D.I (fabs f) ≤ D.I f ∧ D.I f ≤ D.I (fabs f) := by
  have h1 : D.I f ≤ D.I (fabs f) :=
    D.mono hf (D.abs_mem hf) (fun x => by unfold fabs fmax; split <;> grind)
  have h2 : D.I (fun x => -f x) ≤ D.I (fabs f) :=
    D.mono (D.neg_mem hf) (D.abs_mem hf) (fun x => by unfold fabs fmax; split <;> grind)
  rw [D.I_neg hf] at h2
  constructor <;> grind

theorem I_fabs_nonneg {f : α → Rat} (hf : D.L f) : 0 ≤ D.I (fabs f) :=
  D.I_nonneg (D.abs_mem hf) (fun x => by unfold fabs fmax; split <;> grind)

/-! ### 單調收斂定理（在 L 內） -/

/-- 若 L 中的遞增序列 Fₙ 逐點收斂到 f ∈ L，則 I Fₙ → I f -/
theorem monotone_convergence {F : Nat → α → Rat} {f : α → Rat}
    (hF : ∀ n, D.L (F n)) (hf : D.L f)
    (hinc : ∀ n x, F n x ≤ F (n + 1) x) (hconv : ∀ x, Converges (fun n => F n x) (f x)) :
    Converges (fun n => D.I (F n)) (D.I f) := by
  -- Gₙ = f − Fₙ 逐點遞減到 0
  let G : Nat → α → Rat := fun n x => f x - F n x
  have hG : ∀ n, D.L (G n) := fun n => D.sub_mem hf (hF n)
  have hdec : ∀ n x, G (n + 1) x ≤ G n x := fun n x => by
    have := hinc n x; show f x - F (n + 1) x ≤ f x - F n x; grind
  have hG0 : ∀ x, Converges (fun n => G n x) 0 := by
    intro x
    have h := converges_sub (converges_const (f x)) (hconv x)
    rw [show f x - f x = 0 by grind] at h
    exact h
  have hI := D.daniell G hG hdec hG0
  -- I Fₙ = I f − I Gₙ → I f − 0
  have h := converges_sub (converges_const (D.I f)) hI
  rw [show D.I f - 0 = D.I f by grind] at h
  have e : (fun n => D.I f - D.I (G n)) = fun n => D.I (F n) := by
    funext n
    show D.I f - D.I (fun x => f x - F n x) = D.I (F n)
    rw [D.I_sub hf (hF n)]; grind
  rw [e] at h
  exact h

end DaniellSpace

/-! ### 模型：點估值與兩點和 -/

/-- 點估值積分：I f = f x₀（對應 Dirac 測度） -/
def pointEval (x₀ : α) : DaniellSpace α where
  L _ := True
  zero_mem := trivial
  add_mem _ _ := trivial
  smul_mem _ _ _ := trivial
  max_mem _ _ := trivial
  min_mem _ _ := trivial
  I f := f x₀
  I_add _ _ := rfl
  I_smul _ _ _ := rfl
  I_nonneg _ h := h x₀
  daniell _ _ _ h := h x₀

/-- 兩點和：I f = f a + f b -/
def twoPoint (a b : α) : DaniellSpace α where
  L _ := True
  zero_mem := trivial
  add_mem _ _ := trivial
  smul_mem _ _ _ := trivial
  max_mem _ _ := trivial
  min_mem _ _ := trivial
  I f := f a + f b
  I_add _ _ := by grind
  I_smul _ _ _ := by grind
  I_nonneg _ h := by have := h a; have := h b; grind
  daniell F _ _ h := by
    have := CauchyCalculus.converges_add (h a) (h b)
    rw [show (0 : Rat) + 0 = 0 by grind] at this
    exact this

/-! ### 測試 -/

example : (pointEval (3 : Nat)).I (fun n => (n : Rat) + 1) = ((3 : Nat) : Rat) + 1 := rfl
example (f g : Nat → Rat) :
    (twoPoint 0 1).I (fmax f g) + (twoPoint 0 1).I (fmin f g) =
      (twoPoint 0 1).I f + (twoPoint 0 1).I g :=
  (twoPoint 0 1).I_max_add_min trivial trivial
example (f g : Nat → Rat) (h : ∀ x, f x ≤ g x) : (twoPoint 0 1).I f ≤ (twoPoint 0 1).I g :=
  (twoPoint 0 1).mono trivial trivial h

end Daniell
