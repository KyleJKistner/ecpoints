import MRChecks.Faces
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The paired calculation at a changing place

A can be the group of two-cochains modulo boundaries at level r+1.
All cup products used below are bilinear on the integral lifts, even
when the individual terms are not cocycles. B is the upper cup and
π^r B the residual cup included at the last digit. Orthogonality of the
lower condition is required only for the latter. The two modules of
integral cochains are independent of the choice of local action.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Sites

open Finset MRChecks.Interpolation MRChecks.Faces

variable {ι R M N A : Type} [DecidableEq ι] [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup A] [Module R A]

def digit (π : R) (d : ℕ) (B : M →ₗ[R] N →ₗ[R] A) := π^(d+1) • B
def Last (π : R) (b : M →ₗ[R] N →ₗ[R] A) :=
  ∀ u v, π • b u v = 0

def Orth (B : M →ₗ[R] N →ₗ[R] A) (L : Submodule R M) (K : Submodule R N) :=
  ∀ x ∈ L, ∀ y ∈ K, B x y = 0

structure Data (π : R) (B : M →ₗ[R] N →ₗ[R] A)
    (L P : Submodule R M) (K Q : Submodule R N)
    (X : Finset ι → M) (Y : Finset ι → N) (x : M) (y : N)
    (i : ι) (S : Finset ι) : Prop where
  left : Chart π L P X i S
  right : Chart π K Q Y i S
  primary : x ∈ P
  dual : y ∈ Q
  close : ∃ w, y - eval π Y (insert i S) = π^2 • w
  high : Orth B P Q
  low : Orth (digit π (#S) B) L K
  last : Last π (digit π (#S) B)

/-- Only the old character is used here. The local upper action is already
incorporated in B. These actions coincide on reduction. -/
def main (b : M →ₗ[R] N →ₗ[R] A) (X : Finset ι → M) (Y : Finset ι → N)
    (z : ι) (J : Finset ι) : A :=
  ∑ H ∈ J.powerset, b (X (insert z H)) (Y (J \ H))

/-- At an old varying prime the only extra term in the product comes
from the singleton in its scalar action on the second argument. -/
def extra (e : M →ₗ[R] N →ₗ[R] A) (X : Finset ι → M) (Y : Finset ι → N)
    (z i : ι) (J : Finset ι) : A :=
  ∑ H ∈ J.powerset, if i ∈ J \ H then
    e (X (insert z H)) (Y ((J \ H).erase i)) else 0

variable {π : R} {B b : M →ₗ[R] N →ₗ[R] A}
    {L P : Submodule R M} {K Q : Submodule R N}
    {X : Finset ι → M} {Y : Finset ι → N} {x : M} {y : N} {i z : ι} {S J : Finset ι}

theorem drop_left (h : Last π b) {u : M} (hu : ∃ w, u = π • w) (v : N) :
    b u v = 0 := by
  obtain ⟨w,rfl⟩ := hu
  rw [map_smul,LinearMap.smul_apply,h]

theorem drop_right (h : Last π b) (u : M) {v : N} (hv : ∃ w, v = π • w) :
    b u v = 0 := by
  obtain ⟨w,rfl⟩ := hv
  rw [map_smul,h]

/-- Both members of each pair satisfy this identity, with the same sign.
It makes no assumption on which of the two local conditions is unramified. -/
theorem pairing (d : Data π B L P K Q X Y x y i S) :
    B (eval π X (insert i S) - x) y = digit π (#S) B (X S) (Y {i}) := by
  let a := eval π X (insert i S) - x - π ^ #S • X S
  have ha : a ∈ P := error d.left x d.primary
  have ea : eval π X (insert i S) - x = a + π ^ #S • X S :=
    (sub_add_cancel _ _).symm
  have ez : B a y = 0 := d.high a ha y d.dual
  obtain ⟨u,hu,v,hv⟩ := divide d.right y d.close
  rw [ea,map_add,LinearMap.add_apply,ez,zero_add,hv,B.map_smul,
      LinearMap.smul_apply,map_smul,← mul_smul,← pow_succ]
  change digit π (#S) B (X S) (Y {i} + u + π • v) = _
  rw [map_add, map_add, d.low _ (lower d.left (Finset.Subset.refl _)) u hu, map_smul,
    d.last, add_zero,add_zero]

theorem skip_scalar {e : M →ₗ[R] N →ₗ[R] A} (last : Last π e)
    (hz : z ∉ J) (d : Chart π K Q Y i (insert z (J.erase i))) :
    extra e X Y z i J = 0 := by
  unfold extra
  refine sum_eq_zero fun H _ => ?_
  split
  · apply drop_right last _
    apply small d
    exact Finset.ssubset_of_subset_of_ssubset (erase_subset_erase i sdiff_subset)
      (Finset.ssubset_insert (notMem_mono (erase_subset i J) hz))
  · rfl

/-- Every term except one drops, including all terms of the local twist. -/
theorem ordinary (hz : z ∉ J) (hi : i ∈ J)
    (d : Data π B L P K Q X Y x y i (insert z (J.erase i)))
    {e : M →ₗ[R] N →ₗ[R] A} (last : Last π e) :
    B (eval π X (insert z J) - x) y =
      main (digit π (#J) B) X Y z J + extra e X Y z i J := by
  have cz : #(insert z (J.erase i)) = #J := by
    rw [card_insert_of_notMem (notMem_mono (erase_subset i J) hz),card_erase_add_one hi]
  have h := pairing d
  rw [insert_comm i z,insert_erase hi,cz] at h
  have kill := d.last
  rw [cz] at kill
  rw [skip_scalar last hz d.right, add_zero,h]
  unfold main
  rw [sum_eq_single_of_mem (J.erase i) (mem_powerset.mpr (erase_subset _ _)),sdiff_erase_self hi]
  intro H hH nh
  have sub := mem_powerset.mp hH
  by_cases u : i ∈ H
  · apply drop_right kill _
    apply small d.right
    refine Finset.ssubset_of_subset_of_ssubset ?_
      (Finset.ssubset_insert (notMem_mono (erase_subset i J) hz))
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    exact mem_erase.mpr ⟨fun e => hj' (e.symm ▸ u),hj⟩
  · apply drop_left kill _ _
    apply small d.left
    have less : H ⊆ J.erase i := fun j hj =>
      mem_erase.mpr ⟨fun eq => u (eq ▸ hj),sub hj⟩
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨insert_subset_insert z less,fun eq => nh ?_⟩
    simpa only [erase_insert (notMem_mono sub hz),erase_insert (notMem_mono (erase_subset i J) hz)]
      using congrArg (fun v : Finset ι => v.erase z) eq

theorem top_at_test (h : Last π b) (r : Chart π K Q Y z J) :
    main b X Y z J = b (X {z}) (Y J) := by
  unfold main
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _)),sdiff_empty,insert_empty]
  intro H hH hn
  apply drop_right h _
  apply small r
  refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun eq => ?_⟩
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
  have inc : i ∈ J \ H := eq.symm ▸ (mem_powerset.mp hH) hi
  exact (mem_sdiff.mp inc).2 hi

/-- At the zero option the top old coefficients vanish on reduction.
At the one option the two normalized active values are divisible by π². -/
def TestPrime (π : R) (X : Finset ι → M) (Y : Finset ι → N) (z : ι) (J : Finset ι) :=
  ((∃ u, X J = π • u) ∧ (∃ v, Y J = π • v)) ∨
  (Function.Injective (fun u : M => π • u) ∧ Function.Injective (fun v : N => π • v) ∧
   (∃ u, eval π X {z} = π^2 • u) ∧ (∃ v, eval π Y {z} = π^2 • v))

theorem distinguished (d : Data π B L P K Q X Y x y z J) (norm : TestPrime π X Y z J) :
    B (eval π X (insert z J) - x) y = main (digit π (#J) B) X Y z J := by
  rw [pairing d, top_at_test d.last d.right]
  rcases norm with ⟨hx,hy⟩ | ⟨hx,hy,ex,ey⟩
  · rw [drop_left d.last hx,drop_right d.last _ hy]
  · obtain ⟨u,hu,v,hv⟩ := normalized d.left hx ex
    obtain ⟨u',hu',v',hv'⟩ := normalized d.right hy ey
    rw [hv,hv',map_add, map_add,LinearMap.add_apply,
        d.low _ (lower d.left (Finset.Subset.refl _)) u' hu',
        d.low u hu _ (lower d.right (Finset.Subset.refl _)),
        drop_left d.last (show ∃ w, π • v = π • w from ⟨v,rfl⟩),
        drop_right d.last _ (show ∃ w, π • v' = π • w from ⟨v',rfl⟩)]

/-- At a fixed place saturation applies at every proper face. -/
theorem fixed_coeff {F : Submodule R M} {T : Finset ι} (sat : Sat π F)
    (top : X T = 0) (mem : ∀ H ⊂ T, eval π X H ∈ F) :
    ∀ H ⊆ T, X H ∈ F := by
  intro H h
  by_cases e : H = T
  · rw [e,top]
    exact F.zero_mem
  · exact saturated sat (fun _ u =>
      mem _ (Finset.ssubset_of_subset_of_ssubset u (Finset.ssubset_iff_subset_ne.mpr ⟨h,e⟩)))

theorem fixed (l : Sat π L) (k : Sat π K)
    (tx : X (insert z J) = 0) (ty : Y (insert z J) = 0)
    (m : ∀ H ⊂ insert z J, eval π X H ∈ L) (n : ∀ H ⊂ insert z J, eval π Y H ∈ K)
    (hx : x ∈ L) (hy : y ∈ K) (ort : Orth B L K) :
    B (eval π X (insert z J) - x) y = main (digit π (#J) B) X Y z J := by
  have fx := fixed_coeff l tx m
  have fy := fixed_coeff k ty n
  have ex : eval π X (insert z J) ∈ L := by
    unfold eval
    exact L.sum_mem (fun _ h => L.smul_mem _ (fx _ (mem_powerset.mp h)))
  rw [ort _ (L.sub_mem ex hx) _ hy]
  symm
  unfold main
  apply sum_eq_zero
  intro H hh
  have e := ort _ (fx _ (insert_subset_insert z (mem_powerset.mp hh))) _
    (fy (J \ H) (sdiff_subset.trans (subset_insert z J)))
  simp only [digit, LinearMap.smul_apply, e, smul_zero]


/-- A place can supply one of three types of local data. Both coordinates
are classes of two-cochains modulo boundaries, defined separately. -/
inductive Comparison (ι R M N A : Type) [DecidableEq ι] [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup A] [Module R A] (π : R) (z : ι) (J : Finset ι) : A → A → Prop where
  | old (B e : M →ₗ[R] N →ₗ[R] A) (L P : Submodule R M) (K Q : Submodule R N)
      (X : Finset ι → M) (Y : Finset ι → N) (x : M) (y : N) (i : ι)
      (hz : z ∉ J) (hi : i ∈ J) (last : Last π e)
      (d : Data π B L P K Q X Y x y i (insert z (J.erase i))) :
      Comparison ι R M N A π z J (B (eval π X (insert z J) - x) y)
        (main (digit π (#J) B) X Y z J + extra e X Y z i J)
  | test (B : M →ₗ[R] N →ₗ[R] A) (L P : Submodule R M) (K Q : Submodule R N)
      (X : Finset ι → M) (Y : Finset ι → N) (x : M) (y : N)
      (d : Data π B L P K Q X Y x y z J) (norm : TestPrime π X Y z J) :
      Comparison ι R M N A π z J (B (eval π X (insert z J) - x) y)
        (main (digit π (#J) B) X Y z J)
  | same (B : M →ₗ[R] N →ₗ[R] A) (L : Submodule R M) (K : Submodule R N)
      (X : Finset ι → M) (Y : Finset ι → N) (x : M) (y : N)
      (l : Sat π L) (k : Sat π K) (tx : X (insert z J) = 0) (ty : Y (insert z J) = 0)
      (m : ∀ H ⊂ insert z J, eval π X H ∈ L) (n : ∀ H ⊂ insert z J, eval π Y H ∈ K)
      (hx : x ∈ L) (hy : y ∈ K) (ort : Orth B L K) :
      Comparison ι R M N A π z J (B (eval π X (insert z J) - x) y)
        (main (digit π (#J) B) X Y z J)

theorem compare {a b' : A} (h : Comparison ι R M N A π z J a b') : a = b' := by
  cases h with
  | old _ _ _ _ _ _ _ _ _ _ _ hz hi last d => exact ordinary hz hi d last
  | test _ _ _ _ _ _ _ _ _ d norm => exact distinguished d norm
  | same _ _ _ _ _ _ _ l k tx ty m n hx hy ort => exact fixed l k tx ty m n hx hy ort


end MRChecks.Sites
#print axioms MRChecks.Sites.pairing
#print axioms MRChecks.Sites.ordinary
#print axioms MRChecks.Sites.distinguished
#print axioms MRChecks.Sites.fixed
#print axioms MRChecks.Sites.compare
