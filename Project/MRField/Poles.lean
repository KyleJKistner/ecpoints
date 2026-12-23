import MRField.Adapted

/-!
# A uniformizer given by a global element

The omitted coordinate of a principal idèle belongs to the restricted
product of units away from S, even at the omitted place.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Ray
open Finset Place Idele
variable {K : Type} [Field K] [NumberField K] {m n : ℕ}
  {S D : Finset (FinPlace K)} {v : FinPlace K}

variable {u : Set Nat.Primes} {ψ : Hecke K} {x : Idele K}

variable {w : FinPlace K} {α : Kˣ}

structure Pole (S : Finset (FinPlace K)) (v : FinPlace K) (α : Kˣ) : Prop where
  normalized : v.ord (diag α v.place) = 1
  away : ∀ w : FinPlace K, w ∉ S → w ≠ v → isUnitAt w α

theorem Reserve.pole (hr : Reserve n S u) (hv : v ∉ S) :
    ∃ α : Kˣ, Pole S v α := by
  obtain ⟨y,hy,a,e⟩ := hr.clear.factor (single v.place v.uniformizer)
  have h (w : FinPlace K) (hw : w ∉ S) : y w.place ∈ w.place.subgroup :=
    mem_level.mp hy _ (hr.out hw)
  have e' (w : FinPlace K) :
      single v.place v.uniformizer w.place = y w.place * diag a w.place :=
    congrArg (Idele.eval w.place) e
  refine ⟨a,?_,?_⟩
  · have hc := congrArg v.ord (e' v)
    rw [single_same,v.ord_uniformizer,v.ord_mul,mem_subgroup_ord.mpr (h _ hv),zero_add] at hc
    exact hc.symm
  intro w hw hne
  have hc := e' w
  rw [single_ne (show w.place ≠ v.place from fun he => hne (Place.fin.inj he))] at hc
  exact (w.place.subgroup.mul_mem_cancel_left (h w hw)).mp
    (hc ▸ w.place.subgroup.one_mem)

def omitAt (v : FinPlace K) (α : Kˣ) :=
  diag α / single v.place (diag α v.place)

@[simp] theorem omit_same (v : FinPlace K) (α : Kˣ) : omitAt v α v.place = 1 := by
  change diag α v.place / single v.place (diag α v.place) v.place = 1
  rw [single_same,div_self']

theorem omit_other {w : Place K} (hw : w ≠ v.place) (α : Kˣ) :
    omitAt v α w = diag α w := by
  change diag α w / single v.place (diag α v.place) w = _
  rw [single_ne hw,div_one]

theorem omit_level (h : Pole S v α) : omitAt v α ∈ level (region S) := by
  rw [mem_level]
  rintro (w|w) hw
  · exact (hw (.inl ⟨w,rfl⟩)).elim
  by_cases e : w = v
  · subst w
    exact (omit_same v α).symm ▸ v.place.subgroup.one_mem
  rw [omit_other (show Place.fin w ≠ v.place from fun he => e (Place.fin.inj he))]
  exact h.away w (mt in_region.mpr hw) e

theorem part_omit (hv : v ∉ S) (α : Kˣ) :
    part S (omitAt v α) = part S (diag α) := by
  apply Idele.ext
  intro w
  by_cases hw : w ∈ region S
  · rw [part_in _ hw,part_in _ hw]
    exact omit_other (by rintro rfl; exact hv (in_region.mp hw)) _
  rw [part_out _ hw,part_out _ hw]

def label (v : FinPlace K) (α : Kˣ) : Hecke K →* qbar :=
  Hecke.eval (single v.place (diag α v.place))

theorem label_apply (v : FinPlace K) (α : Kˣ) (ψ : Hecke K) :
    label v α ψ = ψ.component v.place (diag α v.place) := rfl

theorem label_inv (v : FinPlace K) (α : Kˣ) (ψ : Hecke K) :
    label v α ψ = (ψ (omitAt v α))⁻¹ := by
  rw [omitAt,map_div,Hecke.apply_diag,one_div,inv_inv]
  rfl

end Ray
end MRField
#print axioms MRField.Ray.Reserve.pole
