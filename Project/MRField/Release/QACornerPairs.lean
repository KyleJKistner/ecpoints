import MRField.Release.QACornerRestrict

/-!
# Local coefficients at all the moving places

At ordinary places the two representatives agree. At the distinguished
pair the difference is in the subgroup of boundaries. We retain separate
vanishing of both products for uses which need that stronger statement.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace QACorner.Levels
open Finset MRChecks MRChecks.Faces MRChecks.Interpolation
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

theorem moving_zero {i : ι}
    (dx : Chart π L P (F.atSite τ) i (insert z (J.erase i)))
    (dy : Chart π K Q (F'.atSite τ) i (insert z (J.erase i)))
    (ha : F'.onlyAt s τ i) (I : Finset ι) (hi : I ⊆ J) (g t : A) :
    X.product Y B I (τ g) (τ t) = 0 := by
  rw [X.product_formula Y B τ (Y.ordinary_action τ dy ha) I hi,Local.top]
  refine sum_eq_zero fun H hh => ?_
  by_cases e : i ∈ H
  · have k : i ∉ I \ H := fun h => (mem_sdiff.mp h).2 e
    have eq := Y.zero_at (OldTerms.without F.out dy (sdiff_subset.trans hi) k) t
    rw [show Y.red (F'.raw (τ t) (I \ H)) = 0 from eq,smul_zero,map_zero]
  · have eq := X.zero_at (OldTerms.without F.out dx ((mem_powerset.mp hh).trans hi) e) g
    rw [show X.red (F.raw (τ g) H) = 0 from eq,map_zero]
    rfl

theorem test_zero (dx : Chart π L P (F.atSite τ) z J)
    (dy : Chart π K Q (F'.atSite τ) z J) (ha : F'.still s τ)
    (I : Finset ι) (hi : I ⊆ J) (g t : A) :
    X.product Y B I (τ g) (τ t) = 0 := by
  rw [X.product_formula Y B τ (Y.constant τ ha) I hi,Local.top]
  refine sum_eq_zero fun H hh => ?_
  by_cases e : H = J
  · have k : I \ H ⊂ J := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset.trans hi,fun eq => ?_⟩
      obtain ⟨i,hi⟩ := dx.many
      exact (mem_sdiff.mp (show i ∈ I \ H from eq.symm ▸ hi)).2 (e.symm ▸ hi)
    have eq := Y.zero_at (small dy k) t
    rw [show Y.red (F'.raw (τ t) (I \ H)) = 0 from eq,smul_zero,map_zero]
  · have k := Finset.ssubset_iff_subset_ne.mpr ⟨(mem_powerset.mp hh).trans hi,e⟩
    have eq := X.zero_at (small dx k) g
    rw [show X.red (F.raw (τ g) H) = 0 from eq,map_zero]
    rfl

theorem ordinary {i : ι} (hi : i ∈ J)
    (dx : Chart π L P (F.atSite τ) i (insert z (J.erase i)))
    (dy : Chart π K Q (F'.atSite τ) i (insert z (J.erase i)))
    (ha : F'.onlyAt s τ i) (g t : A) :
    X.derivative Y B (τ g) (τ t) =
      X.atPair Y B τ (F.atSite τ (insert z (J.erase i))) (F'.atSite τ {i}) g t := by
  rw [X.derivative_formula Y B τ (Y.ordinary_action τ dy ha) g t]
  refine Local.old_term B J i hi _ _ ?_ ?_
  · intro H hh ho hn
    have sub : H ⊆ J.erase i := fun j hj =>
      mem_erase.mpr ⟨fun eq => ho (eq ▸ hj), hh hj⟩
    have k : insert z H ⊂ insert z (J.erase i) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨insert_subset_insert z sub,fun e => hn ?_⟩
      simpa only [erase_insert (notMem_mono hh F.out),
        erase_insert (notMem_mono (erase_subset i J) F.out)] using
          congrArg (fun S : Finset ι => S.erase z) e
    exact X.zero_at (small dx k) g
  · intro H hh ho
    have eq := Y.zero_at (OldTerms.without F.out dy hh ho) t
    exact (congrArg (fun v : W => τ g • v) eq).trans (smul_zero _)

theorem test (dy : Chart π K Q (F'.atSite τ) z J)
    (ha : F'.still s τ) (g t : A) :
    X.derivative Y B (τ g) (τ t) =
      X.atPair Y B τ (F.atSite τ {z}) (F'.atSite τ J) g t := by
  rw [X.derivative_formula Y B τ (Y.constant τ ha) g t]
  refine Local.test_term B J _ _ ?_
  intro H hh hn
  have eq := Y.zero_at (small dy (Finset.ssubset_iff_subset_ne.mpr ⟨hh,hn⟩)) t
  exact (congrArg (fun v : W => τ g • v) eq).trans (smul_zero _)

variable (Z : AddSubgroup (A → A → ZMod p))

def Orth (L : Submodule R (A → U)) (K : Submodule R (A → U')) :=
  ∀ x ∈ L, ∀ y ∈ K, X.atPair Y B τ x y ∈ Z

theorem test_products (dx : Chart π L P (F.atSite τ) z J)
    (dy : Chart π K Q (F'.atSite τ) z J) (ha : F'.still s τ)
    (norm : Sites.TestPrime π (F.atSite τ) (F'.atSite τ) z J)
    (low : X.Orth Y B τ Z L K) :
    X.atPair Y B τ (F.atSite τ J) (F'.atSite τ {z}) ∈ Z ∧
      (fun g t => X.derivative Y B (τ g) (τ t)) ∈ Z := by
  have e := funext fun g => funext fun t => X.test Y B τ dy ha g t
  rw [e]
  rcases norm with ⟨hx,hy⟩ | ⟨hx,hy,ex,ey⟩
  · have first : X.atPair Y B τ (F.atSite τ J) (F'.atSite τ {z}) = 0 := by
      funext g t
      rw [atPair,X.zero_at hx g,map_zero]
      rfl
    have second : X.atPair Y B τ (F.atSite τ {z}) (F'.atSite τ J) = 0 := by
      funext g t
      rw [atPair,Y.zero_at hy t,smul_zero,map_zero]
      rfl
    rw [first,second]
    exact ⟨Z.zero_mem,Z.zero_mem⟩
  · obtain ⟨u,hu,v,hv⟩ := normalized dx hx ex
    obtain ⟨u',hu',v',hv'⟩ := normalized dy hy ey
    constructor
    · convert low _ (lower dx (Subset.refl J)) _ hu' using 1
      funext g t
      rw [atPair,atPair,hv',Pi.add_apply,Pi.smul_apply,map_add,Y.red_pi,add_zero]
    · convert low _ hu _ (lower dy (Subset.refl J)) using 1
      funext g t
      rw [atPair,atPair,hv,Pi.add_apply,Pi.smul_apply,map_add,X.red_pi,add_zero]

theorem difference (dx : Chart π L P (F.atSite τ) z J)
    (dy : Chart π K Q (F'.atSite τ) z J) (ha : F'.still s τ)
    (norm : Sites.TestPrime π (F.atSite τ) (F'.atSite τ) z J)
    (low : X.Orth Y B τ Z L K) :
    (fun g t => X.atPair Y B τ (F.atSite τ J) (F'.atSite τ {z}) g t -
      X.derivative Y B (τ g) (τ t)) ∈ Z := by
  obtain ⟨a,b⟩ := X.test_products Y B τ Z dx dy ha norm low
  exact Z.sub_mem a b

end QACorner.Levels
#print axioms QACorner.Levels.moving_zero
#print axioms QACorner.Levels.test_zero
#print axioms QACorner.Levels.ordinary
#print axioms QACorner.Levels.test
#print axioms QACorner.Levels.test_products
#print axioms QACorner.Levels.difference
