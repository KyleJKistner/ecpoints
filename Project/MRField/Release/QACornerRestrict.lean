import MRField.Release.QACornerBox
import MRChecks.Charts

/-!
# Restricting the old and mixed products

The restriction is computed before quotienting by boundaries. The only
local switch allowed at an ordinary moving place annihilates the dual
polynomial. This gives the same coefficient formula for either option.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace QACorner
open Finset MRChecks MRChecks.Cochains MRChecks.Expansion MRChecks.Action
open MRChecks.Interpolation MRChecks.Faces
variable {ι R G U U' V W T T' A : Type} [DecidableEq ι] [CommRing R] [Group G]
    [AddCommGroup U] [Module R U] [AddCommGroup U'] [Module R U']
    {π : R} {z : ι} {J : Finset ι} {p : ℕ}
    {F : Facets π z J G U} {F' : Facets π z J G U'} {s : R →+* ZMod p}
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    [AddCommGroup T] [DistribMulAction G T] (X : Levels F s V T)
    [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W]
    [AddCommGroup T'] [DistribMulAction G T'] (Y : Levels F' s W T')
    (B : V →+ W →+ ZMod p) (τ : A → G)

def Facets.atSite (F : Facets π z J G U) (τ : A → G) (H : Finset ι) (g : A) :=
  F.raw (τ g) H

theorem Facets.top (F : Facets π z J G U) (τ : A → G) :
    F.atSite τ (insert z J) = 0 := funext fun g => F.missing (τ g)

theorem Facets.eval_at (F : Facets π z J G U) (τ : A → G) (I : Finset ι) (g : A) :
    eval π (F.atSite τ) I g = eval π (F.raw (τ g)) I := by
  simp only [eval,Finset.sum_apply,Pi.smul_apply,Facets.atSite]

/-- Only the switch belonging to i may act nontrivially here. -/
def Facets.onlyAt (F : Facets π z J G U) (s : R →+* ZMod p) (τ : A → G) (i : ι) :=
  ∀ g j, j ∈ J → j ≠ i → F.digit s (τ g) j = 0

def Facets.still (F : Facets π z J G U) (s : R →+* ZMod p) (τ : A → G) :=
  ∀ g i, i ∈ J → F.digit s (τ g) i = 0

theorem ignore_twists (a : ι → ZMod p) (u : Finset ι → W)
    (ha : ∀ i ∈ J, a i = 0 ∨ ∀ I ⊆ J, i ∉ I → u I = 0)
    (l : List ι) (I : Finset ι) (hi : I ⊆ J) : act 0 a l u I = u I := by
  induction l generalizing I with
  | nil => rfl
  | cons i l ih =>
    rw [act,Poly.adjust_apply,ih _ hi]
    by_cases h : i ∈ I
    · rw [ite_eq_left h,ih _ ((erase_subset _ _).trans hi)]
      rcases ha i (hi h) with eq | e
      · rw [eq,zero_smul,add_zero]
      · rw [e _ ((erase_subset _ _).trans hi) (notMem_erase _ _),smul_zero,add_zero]
    · rw [ite_eq_right h,add_zero]

namespace Levels

abbrev product (I : Finset ι) :=
  letI := X.oldAction
  letI := Y.oldAction
  oldCup X.box Y.box B I

abbrev derivative :=
  letI := X.oldAction
  letI := Y.oldAction
  mixed X.box Y.box B

def atPair (u : A → U) (v : A → U') (g t : A) :=
  B (X.red (u g)) (τ g • Y.red (v t))

theorem red_pi (x : U) : X.red (π • x) = 0 := by
  rw [X.smul,X.zero,zero_smul]

theorem zero_at {u : A → U} (h : ∃ w, u = π • w) (g : A) : X.red (u g) = 0 := by
  obtain ⟨w,rfl⟩ := h
  exact X.red_pi _

/-- The local action on the old cocycle agrees coefficientwise with the
residual action. No such assumption is made about arbitrary polynomials. -/
def plain : Prop :=
  letI := X.oldAction
  ∀ g t : A, ∀ I ⊆ J, X.box.read I (τ g • old X.box (τ t)) =
    τ g • X.red (F.raw (τ t) I)

theorem plain_of (h : ∀ g i, i ∈ J → F.digit s (τ g) i = 0 ∨
    ∀ H ⊆ J, i ∉ H → ∃ w, F.atSite τ H = π • w) : X.plain τ := by
  let ax := X.oldAction
  intro g t I hi
  rw [X.read_action _ _ _ hi]
  have hr (H) (hh : H ⊆ J) : X.box.read H (old X.box (τ t)) = X.red (F.raw (τ t) H) :=
    X.box.coeff _ _ hh
  rw [ignore_twists (J := J) _ _ _ _ _ hi,hr _ hi]
  intro i hh
  rcases h g i hh with e | e
  · exact Or.inl e
  right
  intro H hs ho
  rw [hr _ hs,show X.red (F.raw (τ t) H) = 0 from X.zero_at (e H hs ho) t, smul_zero]

theorem constant (h : F.still s τ) : X.plain τ :=
  X.plain_of τ (fun g i hi => Or.inl (h g i hi))

theorem ordinary_action {i : ι} {L P : Submodule R (A → U)}
    (d : Chart π L P (F.atSite τ) i (insert z (J.erase i))) (h : F.onlyAt s τ i) :
    X.plain τ := by
  apply X.plain_of
  intro g j hj
  by_cases e : j = i
  · subst j
    exact Or.inr (fun _ sub out => OldTerms.without F.out d sub out)
  exact Or.inl (h _ _ hj e)

theorem product_formula (hp : Y.plain τ) (I : Finset ι) (hi : I ⊆ J) (g t : A) :
    X.product Y B I (τ g) (τ t) =
      Local.top B I (fun H => X.red (F.raw (τ g) H)) (fun H => τ g • Y.red (F'.raw (τ t) H)) := by
  let ax := X.oldAction
  let ay := Y.oldAction
  unfold product oldCup cup Local.top
  rw [entry_apply]
  refine sum_congr rfl fun H hH => ?_
  rw [hp _ _ _ (sdiff_subset.trans hi),old,X.box.coeff _ _ ((mem_powerset.mp hH).trans hi)]
  rfl

theorem derivative_formula (hp : Y.plain τ) (g t : A) :
    X.derivative Y B (τ g) (τ t) =
      Local.top B J (fun H => X.red (F.raw (τ g) (insert z H)))
        (fun H => τ g • Y.red (F'.raw (τ t) H)) := by
  let ax := X.oldAction
  let ay := Y.oldAction
  unfold derivative mixed cup Local.top
  rw [entry_apply]
  refine sum_congr rfl fun H hH => ?_
  rw [hp _ _ _ sdiff_subset,prime,X.box.coeff _ _ (mem_powerset.mp hH)]
  rfl

end Levels
end QACorner
#print axioms QACorner.Levels.constant
#print axioms QACorner.Levels.ordinary_action
#print axioms QACorner.Levels.product_formula
#print axioms QACorner.Levels.derivative_formula
