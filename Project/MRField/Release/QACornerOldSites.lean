import MRField.Release.QACornerCore

/-!
# Local hypotheses entirely on the old box

These tests omit the marked variable z. In particular, the old support
and the local proofs of the old cup need no new prime or upper vertex.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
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
variable {L P : Submodule R (A → U)} {K Q : Submodule R (A → U')}
    (Z : AddSubgroup (A → A → ZMod p))

def Facets.OldFixed (F : Facets π z J G U) (τ : A → G) (L : Submodule R (A → U)) :=
  Sat π L ∧ ∀ H ⊆ J, eval π (F.atSite τ) H ∈ L

def Facets.OldMoving (F : Facets π z J G U) (τ : A → G) (i : ι)
    (L P : Submodule R (A → U)) :=
  Sat π L ∧ Sat π P ∧ Transverse π L P ∧ ∀ H ⊆ J.erase i,
    eval π (F.atSite τ) H ∈ L ∧ eval π (F.atSite τ) (insert i H) ∈ P

theorem Facets.old_fixed (d : F.fixed τ L) : F.OldFixed τ L :=
  ⟨d.1,fun _ h => d.2 _ (Finset.ssubset_of_subset_of_ssubset h (ssubset_insert F.out))⟩

theorem Facets.old_moving {i : ι} (d : Chart π L P (F.atSite τ) i (insert z (J.erase i))) :
    F.OldMoving τ i L P := by
  refine ⟨d.lo,d.hi,d.trans,?_⟩
  intro H h
  exact ⟨d.low _ (h.trans (subset_insert _ _)),d.high _
    (Finset.ssubset_of_subset_of_ssubset h (ssubset_insert (notMem_mono (erase_subset _ _) F.out)))⟩

theorem Facets.old_finite (d : F.OldFixed τ L) {I : Finset ι} (hi : I ⊆ J) :
    F.atSite τ I ∈ L :=
  saturated d.1 (fun _ h => d.2 _ (h.trans hi))

theorem Facets.old_small {i : ι} (d : F.OldMoving τ i L P)
    {I : Finset ι} (hi : I ⊆ J) (ho : i ∉ I) : ∃ w, F.atSite τ I = π • w := by
  have sub : I ⊆ J.erase i := fun j hj =>
    mem_erase.mpr ⟨fun e => ho (e ▸ hj),hi hj⟩
  have low : F.atSite τ I ∈ L := saturated d.1
    (fun _ h => (d.2.2.2 _ (h.trans sub)).1)
  apply d.2.2.1 _ low (F.atSite τ (insert i I))
  change active π i (F.atSite τ) I ∈ P
  apply saturated d.2.1
  intro H h
  rw [← face π _ _ _ (notMem_mono h ho)]
  exact (d.2.2.2 _ (h.trans sub)).2

namespace Levels

inductive OldSite : Prop where
  | fixed {L : Submodule R (A → U)} {K : Submodule R (A → U')}
      (dx : F.OldFixed τ L) (dy : F'.OldFixed τ K) (ha : F'.still s τ)
      (low : X.Orth Y B τ Z L K)
  | moving {i : ι} {L P : Submodule R (A → U)} {K Q : Submodule R (A → U')}
      (dx : F.OldMoving τ i L P) (dy : F'.OldMoving τ i K Q)
      (ha : F'.onlyAt s τ i)

theorem old_fixed_term (dx : F.OldFixed τ L) (dy : F'.OldFixed τ K)
    (ha : F'.still s τ) (low : X.Orth Y B τ Z L K)
    (I : Finset ι) (hi : I ⊆ J) : (fun g t => X.product Y B I (τ g) (τ t)) ∈ Z := by
  have e : (fun g t => X.product Y B I (τ g) (τ t)) =
      ∑ H ∈ I.powerset, X.atPair Y B τ (F.atSite τ H) (F'.atSite τ (I \ H)) := by
    funext g t
    rw [X.product_formula Y B τ (Y.constant τ ha) I hi]
    simp only [Finset.sum_apply,Local.top,atPair,Facets.atSite]
  rw [e]
  apply Z.sum_mem
  intro H hH
  exact low _ (Facets.old_finite τ dx ((mem_powerset.mp hH).trans hi))
    _ (Facets.old_finite τ dy (sdiff_subset.trans hi))

theorem old_moving_term {i : ι} (dx : F.OldMoving τ i L P) (dy : F'.OldMoving τ i K Q)
    (ha : F'.onlyAt s τ i)
    (I : Finset ι) (hi : I ⊆ J) (g t : A) : X.product Y B I (τ g) (τ t) = 0 := by
  have hy : Y.plain τ := by
    apply Y.plain_of τ
    intro u j hj
    by_cases h : j = i
    · subst j
      exact Or.inr (fun _ hI ho => Facets.old_small τ dy hI ho)
    · exact Or.inl (ha u j hj h)
  rw [X.product_formula Y B τ hy I hi,Local.top]
  refine sum_eq_zero fun H hh => ?_
  by_cases e : i ∈ H
  · have k : i ∉ I \ H := fun h => (mem_sdiff.mp h).2 e
    have e' := Y.zero_at (Facets.old_small τ dy (sdiff_subset.trans hi) k) t
    rw [show Y.red (F'.raw (τ t) (I \ H)) = 0 from e',smul_zero,map_zero]
  · have e' := X.zero_at (Facets.old_small τ dx ((mem_powerset.mp hh).trans hi) e) g
    rw [show X.red (F.raw (τ g) H) = 0 from e',map_zero]
    rfl

theorem old_site (d : X.OldSite Y B τ Z)
    (I : Finset ι) (hi : I ⊆ J) : (fun g t => X.product Y B I (τ g) (τ t)) ∈ Z := by
  cases d with
  | fixed dx dy ha low => exact X.old_fixed_term Y B τ Z dx dy ha low I hi
  | moving dx dy ha =>
    rw [show (fun g t => X.product Y B I (τ g) (τ t)) = 0 from
      funext fun g => funext fun t => X.old_moving_term Y B τ dx dy ha I hi g t]
    exact Z.zero_mem

end Levels
end QACorner
#print axioms QACorner.Facets.old_moving
#print axioms QACorner.Facets.old_small
#print axioms QACorner.Levels.old_fixed_term
#print axioms QACorner.Levels.old_moving_term
#print axioms QACorner.Levels.old_site
