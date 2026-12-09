namespace MiniLogic

inductive Form where
  | atom : Nat → Form
  | bot : Form
  | imp : Form → Form → Form
  | conj : Form → Form → Form
  | disj : Form → Form → Form

def Val := Nat → Prop

def eval (v : Val) : Form → Prop
  | Form.atom n => v n
  | Form.bot => False
  | Form.imp a b => eval v a → eval v b
  | Form.conj a b => eval v a ∧ eval v b
  | Form.disj a b => eval v a ∨ eval v b

def Tautology (φ : Form) : Prop := ∀ v : Val, eval v φ

/- Hilbert 式命題邏輯：以 K、S 與 MP 為核心，另加合取、析取與爆炸公理 -/
inductive Proof : Form → Prop where
  | axK (φ ψ : Form) : Proof (Form.imp φ (Form.imp ψ φ))
  | axS (φ ψ χ : Form) :
      Proof (Form.imp (Form.imp φ (Form.imp ψ χ))
        (Form.imp (Form.imp φ ψ) (Form.imp φ χ)))
  | axAndI (φ ψ : Form) : Proof (Form.imp φ (Form.imp ψ (Form.conj φ ψ)))
  | axAndE1 (φ ψ : Form) : Proof (Form.imp (Form.conj φ ψ) φ)
  | axAndE2 (φ ψ : Form) : Proof (Form.imp (Form.conj φ ψ) ψ)
  | axOrI1 (φ ψ : Form) : Proof (Form.imp φ (Form.disj φ ψ))
  | axOrI2 (φ ψ : Form) : Proof (Form.imp ψ (Form.disj φ ψ))
  | axOrE (φ ψ χ : Form) :
      Proof (Form.imp (Form.imp φ χ)
        (Form.imp (Form.imp ψ χ) (Form.imp (Form.disj φ ψ) χ)))
  | axBot (φ : Form) : Proof (Form.imp Form.bot φ)
  | mp {φ ψ : Form} : Proof (Form.imp φ ψ) → Proof φ → Proof ψ

theorem soundness {φ : Form} (h : Proof φ) : Tautology φ := by
  induction h with
  | axK φ ψ => intro v a b; exact a
  | axS φ ψ χ => intro v a b c; exact a c (b c)
  | axAndI φ ψ => intro v a b; exact ⟨a, b⟩
  | axAndE1 φ ψ => intro v h; exact h.1
  | axAndE2 φ ψ => intro v h; exact h.2
  | axOrI1 φ ψ => intro v a; exact Or.inl a
  | axOrI2 φ ψ => intro v b; exact Or.inr b
  | axOrE φ ψ χ => intro v f g h; exact h.elim f g
  | axBot φ => intro v h; exact h.elim
  | mp hp hq ihp ihq => intro v; exact ihp v (ihq v)

theorem id_proof (φ : Form) : Proof (Form.imp φ φ) :=
  Proof.mp
    (Proof.mp (Proof.axS φ (Form.imp φ φ) φ) (Proof.axK φ (Form.imp φ φ)))
    (Proof.axK φ φ)

theorem id_sound (φ : Form) : Tautology (Form.imp φ φ) :=
  soundness (id_proof φ)

theorem taut_lem (p : Form) : Tautology (Form.disj p (Form.imp p Form.bot)) := by
  intro v
  exact Classical.em (eval v p)

theorem taut_dne (p : Form) :
    Tautology (Form.imp (Form.imp (Form.imp p Form.bot) Form.bot) p) := by
  intro v h
  cases Classical.em (eval v p) with
  | inl hp => exact hp
  | inr hn => exact (h hn).elim

theorem taut_peirce (p q : Form) :
    Tautology (Form.imp (Form.imp (Form.imp p q) p) p) := by
  intro v h
  cases Classical.em (eval v p) with
  | inl hp => exact hp
  | inr hn => exact h (fun hp => (hn hp).elim)

theorem taut_de_morgan (p q : Form) :
    Tautology (Form.imp (Form.imp (Form.conj p q) Form.bot)
      (Form.disj (Form.imp p Form.bot) (Form.imp q Form.bot))) := by
  intro v h
  cases Classical.em (eval v p) with
  | inl hp =>
      cases Classical.em (eval v q) with
      | inl hq => exact (h ⟨hp, hq⟩).elim
      | inr hnq => exact Or.inr hnq
  | inr hnp => exact Or.inl hnp

end MiniLogic
