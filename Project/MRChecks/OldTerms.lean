import MRChecks.Sites

/-!
# Localization of the entire old product

For each old coefficient, keep the two possible terms from the
action on the second argument. We can work either in a quotient by
boundaries or, at the test primes, in actual two-cochains. At a moving
place both pieces vanish separately, before passage to invariants.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.OldTerms
open Finset MRChecks.Sites MRChecks.Interpolation MRChecks.Faces

variable {ι R M N Z : Type} [DecidableEq ι] [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup Z] [Module R Z]

def product (b : M →ₗ[R] N →ₗ[R] Z) (X : Finset ι → M) (Y : Finset ι → N)
    (H : Finset ι) : Z := ∑ D ∈ H.powerset, b (X D) (Y (H \ D))

def twist (e : M →ₗ[R] N →ₗ[R] Z) (X : Finset ι → M) (Y : Finset ι → N)
    (i : ι) (H : Finset ι) : Z :=
  ∑ D ∈ H.powerset, if i ∈ H \ D then e (X D) (Y ((H \ D).erase i)) else 0

variable {π : R} {z i : ι} {J H : Finset ι} {b e : M →ₗ[R] N →ₗ[R] Z}
    {L P : Submodule R M} {K Q : Submodule R N}
    {X : Finset ι → M} {Y : Finset ι → N}

theorem without (hz : z ∉ J) (l : Chart π L P X i (insert z (J.erase i)))
    (sub : H ⊆ J) (out : i ∉ H) : ∃ w, X H = π • w := by
  apply small l
  apply Finset.ssubset_of_subset_of_ssubset _ (Finset.ssubset_insert
    (notMem_mono (erase_subset i J) hz))
  exact fun _ hu => mem_erase.mpr ⟨fun h => out (h ▸ hu), sub hu⟩

theorem ordinary (hz : z ∉ J) (l : Chart π L P X i (insert z (J.erase i)))
    (k : Chart π K Q Y i (insert z (J.erase i)))
    (last : Last π b) (lastE : Last π e) (sub : H ⊆ J) :
    product b X Y H + twist e X Y i H = 0 := by
  have main : product b X Y H = 0 := by
    refine sum_eq_zero fun D hD => ?_
    by_cases hd : i ∈ D
    · apply drop_right last _
      exact without hz k (sdiff_subset.trans sub) (fun h => (mem_sdiff.mp h).2 hd)
    · exact drop_left last (without hz l ((mem_powerset.mp hD).trans sub) hd) _
  rw [main,zero_add]
  refine sum_eq_zero fun D _ => ?_
  split
  · exact drop_right lastE _ (without hz k
      ((erase_subset _ _).trans (sdiff_subset.trans sub)) (notMem_erase _ _))
  · rfl

theorem distinguished (l : Chart π L P X z J) (k : Chart π K Q Y z J)
    (last : Last π b) (sub : H ⊆ J) : product b X Y H = 0 := by
  refine sum_eq_zero fun D hD => ?_
  by_cases hd : D = J
  · apply drop_right last _
    apply small k
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset.trans sub,fun eq => ?_⟩
    obtain ⟨j,hj⟩ := l.many
    exact (mem_sdiff.mp (show j ∈ H \ D from eq.symm ▸ hj)).2 (hd.symm ▸ hj)
  · exact drop_left last (small l
      (Finset.ssubset_iff_subset_ne.mpr ⟨(mem_powerset.mp hD).trans sub,hd⟩)) _

theorem fixed (sx : Sat π P) (sy : Sat π Q)
    (tx : X (insert z J) = 0) (ty : Y (insert z J) = 0)
    (m : ∀ H ⊂ insert z J, eval π X H ∈ P) (n : ∀ H ⊂ insert z J, eval π Y H ∈ Q)
    (ort : Orth b P Q) (sub : H ⊆ J) : product b X Y H = 0 := by
  refine sum_eq_zero fun D hD => ?_
  exact ort _ (fixed_coeff sx tx m _ ((mem_powerset.mp hD).trans (sub.trans (subset_insert z J))))
    _ (fixed_coeff sy ty n _ (sdiff_subset.trans (sub.trans (subset_insert z J))))

end MRChecks.OldTerms
#print axioms MRChecks.OldTerms.ordinary
#print axioms MRChecks.OldTerms.distinguished
#print axioms MRChecks.OldTerms.fixed
