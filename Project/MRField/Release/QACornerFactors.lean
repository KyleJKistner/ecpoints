import MRField.Release.ScoutLatIndex
import MRField.Release.ScoutLatAction

/-! Both finite-cup lifts are changes of parameter of known cost.
The left lift is a power. The right lift is the radical quotient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
namespace QACorner
open MRField MRScout MRScout.Tower MRScout.Reduction MRScout.Lattice
variable {G M Z : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup Z]
    {D : AddMonoid.End M} {ρ σ : DiscreteAction G M} {χ : G → Z → Z}

def powered (sur : Function.Surjective D) (c : ℕ) : Scale D D c where
  out := D^c
  back := AddMonoidHom.id _
  onto := level.surj D c sur
  forward x := DFunLike.congr_fun ((Commute.refl D).pow_left c).eq x
  reverse _ := rfl
  turn _ := rfl

theorem powered_carries (sur : Function.Surjective D) (c : ℕ) (h : ρ.stable D) :
    Carries (powered sur c) ρ ρ where
  out g x := Pass.commute h c g x
  back _ _ := rfl

def radical (P : Family D Z) (c : ℕ) : Scale D (parameter P c) c :=
  (show Index D c from
    ⟨rad P c,fun _ => invariant P,fun _ h => ((mem P).mp h).1⟩).scale

theorem radical_out (P : Family D Z) (c : ℕ) : (radical P c).out = project P c := rfl

theorem radical_back (P : Family D Z) (c : ℕ) (x : M) :
    (radical P c).back (project P c x) = (D^c) x := rfl

theorem radical_carries {P : Family D Z} (law : Pass.Law P ρ σ χ) (c : ℕ) :
    Carries (radical P c) σ (Pass.act c law) where
  out _ _ := rfl
  back g y := by
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (rad P c) y
    exact Pass.commute law.right c g v

end QACorner
#print axioms QACorner.powered_carries
#print axioms QACorner.radical_out
#print axioms QACorner.radical_back
#print axioms QACorner.radical_carries
