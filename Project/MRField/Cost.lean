import MRField.Cyclic
import MRField.Ray

/-!
# Whole-extension conductor on the fixed algebraic closure

The ideal is in the ring of integers of the chosen complex copy of k.
At each place the exponent of a faithful character dominates the
exponent of every character that factors through the extension.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

variable {k : Type} [Field k] [NumberField k]
namespace Character
variable (χ ψ : Character k)

def cost : ℕ := Cond.size (Arch.idele k χ)

theorem cost_pos : 0 < χ.cost := Cond.pos _

theorem cost_pow (i : ℕ) : (χ ^ i).cost ≤ χ.cost := by
  rw [cost,cost,map_pow]
  exact Cond.pow _ _

theorem cost_div : (χ / ψ).cost ≤ χ.cost * ψ.cost := by
  rw [cost,cost,cost,map_div]
  exact Cond.div _ _

theorem depth_le (h : ψ.cut ≤ χ.cut) (v : FinPlace (Arch.number k)) :
    Cond.depth (Arch.idele k ψ) v ≤ Cond.depth (Arch.idele k χ) v := by
  obtain ⟨i,rfl⟩ := (χ.power ψ).mp h
  rw [map_pow]
  exact Cond.pow_le _ _ _

theorem ideal_eq (h : ψ.cut = χ.cut) :
    Cond.ideal (Arch.idele k ψ) = Cond.ideal (Arch.idele k χ) := by
  have ed := fun v => le_antisymm (χ.depth_le ψ h.le v) (ψ.depth_le χ h.ge v)
  have er : Cond.ram (Arch.idele k ψ) = Cond.ram (Arch.idele k χ) := by
    ext v
    rw [← Cond.positive, ← Cond.positive,ed]
  simp only [Cond.ideal,er,ed]

end Character

/-- Finite conductor of a cyclic extension, with value zero off that domain. -/
def condIdeal (L : Ext k) : Ideal (𝓞 (Arch.number k)) :=
  if h : ∃ χ : Character k, χ.cut = L then Cond.ideal (Arch.idele k h.choose) else 0

def conductor (L : Ext k) : ℕ := (condIdeal L).absNorm

namespace Character
variable (χ : Character k)

theorem marked : condIdeal χ.cut = Cond.ideal (Arch.idele k χ) := by
  have h : ∃ ψ : Character k, ψ.cut = χ.cut := ⟨χ,rfl⟩
  rw [condIdeal, dite_eq_left h]
  exact χ.ideal_eq _ h.choose_spec

@[simp] theorem marked_cost : conductor χ.cut = χ.cost := by
  rw [conductor,marked]
  rfl

end Character

def fields (k : Type) [Field k] [NumberField k] (d X : ℕ) : Set (Ext k) :=
  {L | Cyclic d L ∧ conductor L ≤ X}

def marks (k : Type) [Field k] [NumberField k] (d X : ℕ) : Set (Character k) :=
  {χ | orderOf χ = d ∧ χ.cost ≤ X}

def allMarks (k : Type) [Field k] [NumberField k] (d X : ℕ) : Set (Character k) :=
  {χ | χ ^ d = 1 ∧ χ.cost ≤ X}

variable (k) {d : ℕ} (X : ℕ)
theorem all_finite (hd : d ≠ 0) : (allMarks k d X).Finite := by
  apply ((Ray.finite_support hd (Arch.number k) X).preimage (Arch.idele k).injective.injOn).subset
  rintro χ ⟨h,hx⟩
  exact ⟨by rw [← map_pow,h,map_one],hx⟩

theorem marks_sub : marks k d X ⊆ allMarks k d X := by
  rintro χ ⟨h,hx⟩
  exact ⟨h ▸ pow_orderOf_eq_one _,hx⟩

theorem marks_finite (hd : d ≠ 0) : (marks k d X).Finite :=
  (all_finite k X hd).subset (marks_sub k X)

theorem fields_image (d : ℕ) : fields k d X = Character.cut '' marks k d X := by
  ext L
  constructor
  · rintro ⟨h,hx⟩
    obtain ⟨χ,rfl,rfl⟩ := Character.exists_primitive L h
    exact ⟨χ,⟨rfl,χ.marked_cost ▸ hx⟩,rfl⟩
  · rintro ⟨χ,⟨rfl,hx⟩,rfl⟩
    exact ⟨χ.property,by rwa [χ.marked_cost]⟩

theorem fields_finite (hd : d ≠ 0) : (fields k d X).Finite := by
  rw [fields_image]
  exact (marks_finite k X hd).image _

end MRField
#print axioms MRField.fields_finite
#print axioms MRField.Character.marked_cost
