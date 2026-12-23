import MRField.RestrictionLoss
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Inflation cost for the dual test, without choosing a dual basis -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace MRField.Detection
open MRChecks MRChecks.ScalarRows Module LinearMap
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Γ D : Type} [Group Γ] [Group D] {φ : Γ →* D}
    (S : Space p φ) (U : Submodule (ZMod p) S.H)

def invisible : Submodule (ZMod p) S.E :=
  LinearMap.ker (LinearMap.pi fun g : φ.ker => S.x g.val)

theorem invisible_iff (x : S.E) :
    x ∈ invisible S ↔ ∀ g ∈ φ.ker, S.x g x = 0 := by
  rw [invisible,mem_ker,funext_iff]
  exact ⟨fun h g hg => h ⟨g,hg⟩,fun h g => h g.val g.prop⟩

variable [Fintype D] [Module.Finite (ZMod p) S.H]
    (hi : ∀ e, (∀ g, S.x g e = 0) → e = 0)
include hi

theorem invisible_rank :
    finrank (ZMod p) (invisible S) ≤ Fintype.card D * finrank (ZMod p) S.H := by
  let f := (project S ⊥).domRestrict (invisible S)
  have h : ∀ e, f e ∈ LinearMap.range (inflate S ⊥) := by
    intro e
    apply factors
    exact (invisible_iff S _).mp e.prop
  let j := f.codRestrict _ h
  have hj : Function.Injective j := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro e he
    have h₀ : e.val ∈ LinearMap.ker (project S ⊥) :=
      congrArg Subtype.val (show j e = 0 from he)
    exact Subtype.ext (hi _ ((kernel_iff S ⊥ _).mp h₀))
  exact (LinearMap.finrank_le_finrank_of_injective hj).trans
    ((inflate S ⊥).finrank_range_le.trans (dimension S ⊥))

variable {d : ℕ} {M : ℝ}

theorem dual [Fintype (Functional S)]
    (h : (Fintype.card (Functional S) : ℝ) * d +
      Fintype.card D * (finrank (ZMod p) S.H : ℝ) ≤ M) :
    Nonempty (Inflation.Dual S d M) := by
  refine ⟨{
    K := Functional S
    test := id
    separates := fun u hu => (Module.forall_dual_apply_eq_zero_iff (ZMod p) u).mp hu
    Base := invisible S
    inflate := Submodule.subtype _
    van := fun e h => ⟨⟨e,(invisible_iff S e).mpr h⟩,rfl⟩
    room := ?_ }⟩
  exact le_trans (add_le_add le_rfl (by exact_mod_cast invisible_rank S hi)) h

end MRField.Detection
#print axioms MRField.Detection.dual
