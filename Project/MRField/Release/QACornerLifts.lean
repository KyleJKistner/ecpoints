import MRField.Release.QACornerFixed
import MRField.Release.QACornerContinuity
import MRField.FieldLadder

/-!
# The same lifts at every place

Only the original fixed conditions and the two transverse conditions at
moving places are needed to enter the ladder. The L and P in a chart are
the conditions at options zero and one, in that order.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace QACorner
open Finset MRChecks MRChecks.Cochains MRChecks.Expansion MRChecks.Interpolation
open MRChecks.Faces MRChecks.Lifted MRChecks.Power MRChecks.Digits
variable {ι R G U V T A : Type} [DecidableEq ι] [CommRing R] [Group G]
    [AddCommGroup U] [Module R U] {π : R} {z : ι} {J : Finset ι}
    {F : Facets π z J G U} {p : ℕ} {s : R →+* ZMod p}
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    [AddCommGroup T] [DistribMulAction G T]
    (X : Levels F s V T) (τ : A → G) (P : Submodule R (A → U))

def Admissible (F : Facets π z J G U) (τ : A → G) (P : Submodule R (A → U)) :=
  F.fixed τ P ∨ ∃ i S L, insert i S = insert z J ∧
    Chart π L P (F.atSite τ) i S

theorem Admissible.sat (d : Admissible F τ P) : Sat π P := by
  rcases d with h | ⟨_,_,_,_,h⟩
  · exact h.1
  · exact h.hi

theorem Admissible.low (d : Admissible F τ P) :
    eval π (F.atSite τ) (insert z J) ∈ P ⊔ multiples π (#J) (A → U) := by
  rcases d with h | ⟨i,S,L,e,h⟩
  · exact Submodule.mem_sup_left (Facets.finite_eval τ h)
  have size : #S = #J := by
    have c := congrArg Finset.card e
    rw [card_insert_of_notMem h.out,card_insert_of_notMem F.out] at c
    exact Nat.succ.inj c
  rw [← e,← size]
  exact Charts.moving h

namespace Levels

def tests {Place : Type} {A : Place → Type} (τ : ∀ v, A v → G)
    (P : ∀ v, Submodule R (A v → U)) (d : ∀ v, Admissible F (τ v) (P v)) :
    letI := X.oldAction
    Tests X.box (fun v => A v → U) := by
  letI := X.oldAction
  exact {
    restrict := fun v => {
      toFun := fun f => f ∘ τ v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    condition := P
    sat := fun v => Admissible.sat _ _ (d v) }

def total (F : Facets π z J G U) (g : G) := eval π (F.raw g) (insert z J)
def high (x : G → U) (g : G) := X.hi (x g)
def delta (x : G → U) (g : G) := X.hi (total F g) - X.hi (x g)

/-- A finite local representative of the chosen upper cochain, together
with the two digits of approximation used for division by π. -/
def LocalLift (x : G → U) : Prop :=
  ∃ u ∈ P, (∀ g, X.high x (τ g) = X.hi (u g)) ∧
    ∃ v, u - eval π (F.atSite τ) (insert z J) = π^2 • v

variable [TopologicalSpace G]

structure Solution where
  val : G → U
  lc : IsLocallyConstant (X.high val)
  cross : Crossed (X.high val)
  close : ∀ g, ∃ w, val g - total F g = π^2 • w

theorem solve {Place : Type} {A : Place → Type} (τ : ∀ v, A v → G)
    (P : ∀ v, Submodule R (A v → U)) (d : ∀ v, Admissible F (τ v) (P v))
    (B : letI := X.oldAction; Ladder X.box (X.tests τ P d))
    (lc : letI := X.oldAction; ∀ f, FromHigh X.box (X.tests τ P d) B f →
      IsLocallyConstant (X.high f)) :
    ∃ x : X.Solution, ∀ v, X.LocalLift (τ v) (P v) x.val := by
  let ax := X.oldAction
  let C := X.tests τ P d
  have entered : Local X.box C (#J) (evaluation X.box) := by
    intro v
    rw [specialize]
    exact Admissible.low _ _ (d v)
  obtain ⟨x,hx,ex⟩ := correct X.box C B entered
  refine ⟨⟨x,lc x hx,corrected X.box C B hx,ex⟩,?_⟩
  intro v
  obtain ⟨u,hu,e⟩ := choose_local X.box C B hx v
  refine ⟨u,hu,?_,close_at X.box C ex v e⟩
  intro g
  obtain ⟨r,hr⟩ := e
  have h : x (τ v g) - u g ∈ multiples π (#J+2) U := ⟨r g,congrFun hr g⟩
  exact sub_eq_zero.mp ((map_sub X.hi _ _).symm.trans (X.kills _ h))

end Levels
end QACorner
#print axioms QACorner.Admissible.low
#print axioms QACorner.Levels.tests
#print axioms QACorner.Levels.solve
