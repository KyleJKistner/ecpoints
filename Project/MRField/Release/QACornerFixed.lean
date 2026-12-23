import MRField.Release.QACornerPairs

/-! Fixed primes, including unvaried options. No cocycle condition on
either intermediate two-cochain is used in taking the quotient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace QACorner
open Finset MRChecks MRChecks.Interpolation MRChecks.Faces MRChecks.Cochains
variable {ι R G U U' V W T T' A : Type} [DecidableEq ι] [CommRing R] [Group G]
    [AddCommGroup U] [Module R U] [AddCommGroup U'] [Module R U']
    {π : R} {z : ι} {J : Finset ι} {p : ℕ}
    {F : Facets π z J G U} {F' : Facets π z J G U'} {s : R →+* ZMod p}
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    [AddCommGroup T] [DistribMulAction G T] (X : Levels F s V T)
    [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W]
    [AddCommGroup T'] [DistribMulAction G T'] (Y : Levels F' s W T')
    (B : V →+ W →+ ZMod p) (τ : A → G)

def Facets.fixed (F : Facets π z J G U) (τ : A → G) (L : Submodule R (A → U)) :=
  Sat π L ∧ ∀ H ⊂ insert z J, eval π (F.atSite τ) H ∈ L

variable {L : Submodule R (A → U)} {K : Submodule R (A → U')}
    (Z : AddSubgroup (A → A → ZMod p))

theorem Facets.finite (d : F.fixed τ L) (I : Finset ι) (hi : I ⊆ insert z J) :
    F.atSite τ I ∈ L :=
  Sites.fixed_coeff d.1 (F.top τ) d.2 _ hi

theorem Facets.finite_eval (d : F.fixed τ L) :
    eval π (F.atSite τ) (insert z J) ∈ L :=
  L.sum_mem fun _ h => L.smul_mem _ (Facets.finite τ d _ (mem_powerset.mp h))

namespace Levels

theorem fixed_product (dx : F.fixed τ L) (dy : F'.fixed τ K)
    (ha : F'.still s τ) (low : X.Orth Y B τ Z L K)
    (I : Finset ι) (hi : I ⊆ J) : (fun g t => X.product Y B I (τ g) (τ t)) ∈ Z := by
  have e : (fun g t => X.product Y B I (τ g) (τ t)) =
      ∑ H ∈ I.powerset, X.atPair Y B τ (F.atSite τ H) (F'.atSite τ (I \ H)) := by
    funext g t
    rw [X.product_formula Y B τ (Y.constant τ ha) _ hi]
    simp only [sum_apply,Local.top,atPair,Facets.atSite]
  rw [e]
  apply Z.sum_mem
  intro H hH
  exact low _ (Facets.finite τ dx _ ((mem_powerset.mp hH).trans (hi.trans (subset_insert z J))))
    _ (Facets.finite τ dy _ (sdiff_subset.trans (hi.trans (subset_insert z J))))

theorem fixed_derivative (dx : F.fixed τ L) (dy : F'.fixed τ K)
    (ha : F'.still s τ) (low : X.Orth Y B τ Z L K) :
    (fun g t => X.derivative Y B (τ g) (τ t)) ∈ Z := by
  have e : (fun g t => X.derivative Y B (τ g) (τ t)) =
      ∑ H ∈ J.powerset, X.atPair Y B τ (F.atSite τ (insert z H)) (F'.atSite τ (J \ H)) := by
    funext g t
    rw [X.derivative_formula Y B τ (Y.constant τ ha)]
    simp only [sum_apply,Local.top,atPair,Facets.atSite]
  rw [e]
  apply Z.sum_mem
  intro H hH
  exact low _ (Facets.finite τ dx _ (insert_subset_insert z (mem_powerset.mp hH)))
    _ (Facets.finite τ dy _ (sdiff_subset.trans (subset_insert z J)))

end Levels
end QACorner
#print axioms QACorner.Facets.finite_eval
#print axioms QACorner.Levels.fixed_product
#print axioms QACorner.Levels.fixed_derivative
