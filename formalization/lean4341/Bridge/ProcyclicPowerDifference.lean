import Bridge.PowerBlocks
import Bridge.ProcyclicSchemeDifference

/-!
# Integral differences at a nontrivial step

For N = q p the image of the q-step difference in any additive
commutative group is exactly the kernel of each relative sum. This
uses the full integral lattice, including arbitrary torsion.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4900

namespace ECPoints.Global.RelativeVariety
open RelativeTwist
open scoped Fin.CommRing Classical

variable {p q N : ℕ} [NeZero p] [NeZero q] [NeZero N] (h : N = q*p)
  {P : Type} [AddCommGroup P]

lemma block_step (i : Fin q) (j : Fin p) :
    blockIndex h (i,j+1) = blockIndex h (i,j) + q := by
  have he : j+1 = ((j.val+1 : ℕ) : Fin p) := by
    rw [Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self]
  have cast (x : ℕ) : ((x % N : ℕ) : Fin N) = x := by
    ext
    rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_mod]
  rw [block_apply,block_apply,he,kernel_val,kernel_val,Fin.val_natCast,
      ← Nat.mul_mod_mul_left,← h,cast,Nat.mul_add,Nat.mul_one,Nat.cast_add,add_assoc]

lemma step_mem (x : Fin N → P) :
    (fun a : Fin N => x (a+q) - x a) ∈ normZero (kernel h) P := by
  apply (block_iff h _).mpr
  intro i
  simp only [← block_step h,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) (fun j => x (blockIndex h (i,j))))

lemma step_full (x : Tuples (kernel h) P) :
    ∃ y : Fin N → P, ∀ a, y (a+q) - y a = x.val a := by
  have hh := (block_iff h x.val).mp x.property
  choose z hz using fun i => CyclotomicVariety.difference
    (fun j => x.val (blockIndex h (i,j))) (hh i)
  let y := fun a => z ((blockIndex h).symm a).1 ((blockIndex h).symm a).2
  have hy (i : Fin q) (j : Fin p) : y (blockIndex h (i,j)) = z i j := by
    unfold y
    rw [Equiv.symm_apply_apply]
  refine ⟨y,fun a => ?_⟩
  obtain ⟨⟨i,j⟩,rfl⟩ := (blockIndex h).surjective a
  rw [← block_step h,hy,hy,hz]

end ECPoints.Global.RelativeVariety

#print axioms ECPoints.Global.RelativeVariety.block_step
#print axioms ECPoints.Global.RelativeVariety.step_mem
#print axioms ECPoints.Global.RelativeVariety.step_full
