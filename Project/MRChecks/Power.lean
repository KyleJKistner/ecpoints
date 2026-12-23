import MRChecks.Action
import MRChecks.Raw

/-!
# Precision gained from the differential equation on a box

Even before integrality of the highest divided difference has been
established, its differential at the upper action has the *full*
predicted divisibility. The proof uses only the proper coefficients.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Power

open Finset MRChecks.Action MRChecks.Interpolation MRChecks.Raw
variable {R : Type} [CommRing R] (π : R)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def multiples (n : ℕ) (M : Type) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := {x | ∃ y : M, x = π ^ n • y}
  zero_mem' := ⟨0, (smul_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨y,rfl⟩ ⟨z,rfl⟩
    exact ⟨y+z,(smul_add _ _ _).symm⟩
  smul_mem' := by
    rintro c _ ⟨y,rfl⟩
    exact ⟨c • y,smul_comm _ _ _⟩

def regular (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∀ n : ℕ, Function.Injective fun x : M => π^n • x

theorem weaken {r n : ℕ} (h : r ≤ n) : multiples π n M ≤ multiples π r M := by
  rintro _ ⟨y,rfl⟩
  exact ⟨π^(n-r) • y,by rw [← mul_smul, ← pow_add,Nat.add_sub_of_le h]⟩

theorem final_digit (cancel : regular π M) {n : ℕ} {x : M}
    (h : π^n • x ∈ multiples π (n+1) M) : x ∈ multiples π 1 M := by
  obtain ⟨y,hy⟩ := h
  refine ⟨y,cancel n ?_⟩
  dsimp only
  rw [hy,pow_succ,mul_smul,pow_one]

variable {ι : Type} [DecidableEq ι]

theorem interpolate (X : Finset ι → M) (B S : Finset ι)
    (dis : Disjoint B S)
    (lower : ∀ T ⊂ S, diff X B T ∈ multiples π (#T) M) :
    ∃ Y : Finset ι → M, (∀ T ⊂ S, eval π Y T = X (B ∪ T)) ∧
      X (B ∪ S) = diff X B S + eval π Y S := by
  classical
  have digits (T : Finset ι) :
      ∃ y : M, (T ⊂ S → diff X B T = π^#T • y) ∧ (T = S → y = 0) := by
    by_cases ht : T ⊂ S
    · obtain ⟨y,hy⟩ := lower T ht
      exact ⟨y,fun _ => hy,fun he => False.elim ((Finset.ssubset_iff_subset_ne.mp ht).2 he)⟩
    · exact ⟨0,fun hh => False.elim (ht hh),fun _ => rfl⟩
  choose Y hy hz using digits
  refine ⟨Y,?_,?_⟩
  · intro T ht
    have dt := dis.mono_right (Finset.ssubset_iff_subset_ne.mp ht).1
    rw [← reconstruct X _ _ dt]
    exact sum_congr rfl fun U hu =>
      (hy _ (Finset.ssubset_of_subset_of_ssubset (mem_powerset.mp hu) ht)).symm
  · rw [← reconstruct X B S dis]
    have mem : S ∈ S.powerset := mem_powerset.mpr (Finset.Subset.refl S)
    unfold eval
    rw [← add_sum_erase _ _ mem, ← add_sum_erase S.powerset (fun H => π^#H • Y H) mem,
      hz _ rfl,smul_zero,zero_add]
    refine congrArg (fun z => diff X B S + z) (sum_congr rfl fun U hu => ?_)
    exact hy U (Finset.ssubset_iff_subset_ne.mpr
      ⟨mem_powerset.mp (mem_erase.mp hu).2,(mem_erase.mp hu).1⟩)

theorem finite_defect (X : Finset ι → M) (B S : Finset ι)
    (dis : Disjoint B S) (a : ι → R) (l : List ι) (A C : M →ₗ[R] N)
    (lower : ∀ T ⊂ S, diff X B T ∈ multiples π (#T) M)
    (eq : ∀ T ⊆ S, factor π a T l • A (X (B ∪ T)) + C (X (B ∪ T)) ∈ multiples π (#S) N) :
    factor π a S l • A (diff X B S) + C (diff X B S) ∈ multiples π (#S) N := by
  obtain ⟨Y,face,miss⟩ := interpolate π X B S dis lower
  let P := fun H => act π a l (fun U => A (Y U)) H + C (Y H)
  have peval (T : Finset ι) :
      eval π P T = factor π a T l • A (eval π Y T) + C (eval π Y T) := by
    unfold P
    rw [show eval π (fun H => act π a l (fun U => A (Y U)) H + C (Y H)) T =
        eval π (act π a l (fun U => A (Y U))) T + eval π (fun U => C (Y U)) T
        by simp only [eval,smul_add,sum_add_distrib], eval_act]
    simp only [eval,map_sum,map_smul]
  let L := multiples π (#S) N
  have lv (T : Finset ι) (ht : T ⊂ S) : eval π P T ∈ L := by
    rw [peval,face T ht]
    exact eq T (Finset.ssubset_iff_subset_ne.mp ht).1
  have top : eval π P S ∈ L := by
    have v : π ^ (#S) • P S ∈ L := ⟨P S,rfl⟩
    simpa using L.add_mem (proper π L P S lv) v
  have actual := eq S (Finset.Subset.refl _)
  rw [miss,map_add,map_add,smul_add,add_add_add_comm,← peval] at actual
  simpa using L.sub_mem actual top

theorem full_defect (X : Finset ι → M) (B S : Finset ι)
    (dis : Disjoint B S) (a : ι → R) (l : List ι) (A C : M →ₗ[R] N)
    (lower : ∀ T ⊂ S, diff X B T ∈ multiples π (#T) M)
    (eq : ∀ T ⊆ S, factor π a T l • A (X (B ∪ T)) + C (X (B ∪ T)) = 0) :
    factor π a S l • A (diff X B S) + C (diff X B S) ∈ multiples π (#S) N :=
  finite_defect π X B S dis a l A C lower (fun T h => by
    rw [eq T h]
    exact Submodule.zero_mem _)

/-- Cancel a power of the uniformizer in a congruence to a saturated
local condition. The product of local modules may be used for M. -/
theorem near (L : Submodule R M)
    (sat : ∀ (m : ℕ) (x : M), π^m • x ∈ L → x ∈ L) {n k : ℕ} {x : M}
    (h : π^n • x ∈ L ⊔ multiples π (n+k) M) : x ∈ L ⊔ multiples π k M := by
  obtain ⟨u,hu,_,⟨v,rfl⟩,eq⟩ := Submodule.mem_sup.mp h
  rw [pow_add,mul_smul] at eq
  have w : x - π^k • v ∈ L := by
    apply sat n
    rwa [smul_sub,← eq,add_sub_cancel_right]
  exact Submodule.mem_sup.mpr ⟨_,w,_,⟨v,rfl⟩,sub_add_cancel _ _⟩

end MRChecks.Power
#print axioms MRChecks.Power.full_defect
