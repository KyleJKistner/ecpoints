import MRField.ReserveProduct

/-! # A conditional product with the required excess above the finite tail budget -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Sampling.Uniform
open Finset Function
open scoped Classical BigOperators
variable {I : Type} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]
    {D : I → Type} (p : ∀ i, X i → D i)
    {P : (∀ i, X i) → Prop} {ε : ℝ}

def marked (p : ∀ i, X i → D i) (i : I) (x : X i) : Set.range (p i) := ⟨p i x,x,rfl⟩

abbrev Record (p : ∀ i, X i → D i) := ∀ i, Set.range (p i)
abbrev Cell (y : Record p) (i : I) := {x : X i // marked p i x = y i}
def forget (y : Record p) (z : ∀ i, Cell p y i) (i : I) : X i := (z i).val

omit [Fintype I] [∀ i, Fintype (X i)] in
theorem equal_record (y : Record p) (i : I) (x z : Cell p y i) : p i x.val = p i z.val :=
  congrArg Subtype.val (x.prop.trans z.prop.symm)

instance cell_ne (y : Record p) (i : I) : Nonempty (Cell p y i) := by
  obtain ⟨x,hx⟩ := (y i).prop
  exact ⟨⟨x,Subtype.ext hx⟩⟩

theorem Dense.condition (h : Dense ε P) :
    ∃ y : Record p, Dense ε (fun z => P (forget p y z)) := by
  let _ (i : I) : Fintype (Set.range (p i)) := Fintype.ofFinite _
  exact h.choose (splitReadings (marked p))

theorem single_fibre [∀ i, Nonempty (X i)] {r : ℕ} {C : ℝ}
    (hc : 0 ≤ C) (h : C < prob P * ((r : ℝ) + 1)) :
    ∃ y : Record p, (∃ z, P (forget p y z)) ∧
      C < prob (fun z => P (forget p y z)) * ((r : ℝ) + 1) := by
  have hr : 0 < (r:ℝ) + 1 := by positivity
  have he := div_lt_iff₀ hr |>.mpr h
  have hd : Dense (C / ((r:ℝ)+1)) P := by
    rw [Dense,Nat.card_eq_fintype_card (α := ∀ i, X i)]
    rw [uniform] at he
    exact (lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp he
  obtain ⟨y,hy⟩ := hd.condition p
  have hh := div_nonneg hc hr.le
  exact ⟨y,hy.nonempty hh,(div_lt_iff₀ hr).mp (hy.prob_lt hh)⟩

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.single_fibre
