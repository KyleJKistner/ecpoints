import MRField.Release.ScoutTower
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# A single change on the second side

Divide out the stationary right radical on the whole divisible module.
At every finite level the new module has exactly the same cardinality as
the source. This uses SAV.card_ker_comp in the two orders.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace MRScout.Reduction
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z]
    {D : AddMonoid.End M} {F : AddMonoid.End N} {c : ℕ}

structure Cover (P : Family D Z) (F : AddMonoid.End N) (c : ℕ) where
  q : M →+ N
  onto : Surjective q
  comm (x : M) : q (D x) = F (q x)
  ker : q.ker = rad P c
  bound : Bounded P c

variable (P : Family D Z) (c : ℕ)
abbrev Target := M ⧸ rad P c

def project : M →+ Target P c := QuotientAddGroup.mk' (rad P c)

def parameter : AddMonoid.End (Target P c) :=
  QuotientAddGroup.lift (rad P c) ((project P c).comp D) (by
    intro x hx
    change project P c (D x) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr (invariant P hx))

def quotient (bound : Bounded P c) : Cover P (parameter P c) c where
  q := project P c
  onto := QuotientAddGroup.mk'_surjective _
  comm _ := rfl
  ker := QuotientAddGroup.ker_mk' _
  bound := bound

variable {P c} (f : Cover P F c) {r : ℕ}

theorem killed (x : M) : f.q x = 0 ↔ x ∈ rad P c := by
  change x ∈ f.q.ker ↔ _
  rw [f.ker]

theorem powers (r : ℕ) (x : M) : f.q ((D ^ r) x) = (F ^ r) (f.q x) := by
  induction r with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih => rw [pow_succ',pow_succ',end_mul,end_mul,f.comm,ih]

include f in
theorem surj : Surjective F := by
  intro y
  obtain ⟨x,rfl⟩ := f.onto y
  obtain ⟨w,rfl⟩ := P.onto x
  exact ⟨_,(f.comm w).symm⟩

include f in
theorem size (hfin : Finite (level D c)) (r : ℕ) :
    Nat.card (level F r) = Nat.card (level D r) := by
  have : Finite (rad P c) := Finite.of_injective
    (AddSubgroup.inclusion (f.bound c)) (AddSubgroup.inclusion_injective _)
  have : Finite f.q.ker := by rw [f.ker];infer_instance
  have e : (F ^ r : AddMonoid.End N).comp f.q = f.q.comp (D ^ r) :=
    AddMonoidHom.ext fun x => (powers f r x).symm
  change Nat.card (F ^ r : AddMonoid.End N).ker = Nat.card (D ^ r : AddMonoid.End M).ker
  apply mul_left_cancel₀ (show Nat.card f.q.ker ≠ 0 from Nat.card_pos.ne')
  exact (SAV.card_ker_comp f.q (F ^ r) f.onto).symm.trans
    ((congrArg (fun g : M →+ N => Nat.card g.ker) e).trans
      ((SAV.card_ker_comp (D ^ r) f.q (level.surj D r P.onto)).trans (mul_comm _ _)))

theorem above {v : M} (hv : (F^r) (f.q v) = 0) : (D^r) v ∈ rad P c :=
  (killed f _).mp ((powers f r v).trans hv)

theorem high {v : M} (hv : (F^r) (f.q v) = 0) : (D^(r+c)) v = 0 := by
  rw [Nat.add_comm,pow_add,end_mul]
  exact (mem P).mp (above f hv) |>.1

theorem test {u : M} (hu : (D^(r+c)) u = 0)
    (v : M) (hv : f.q v = 0) : P.b (r+c) u v = 0 :=
  ((mem P).mp (nested P (Nat.le_add_left c r) ((killed f _).mp hv))).2 _ hu

theorem annihilate (u : M) (hu : (D^c) u = 0)
    (v : M) (hv : (F^r) (f.q v) = 0) : P.b (r+c) u v = 0 := by
  have hy := high f hv
  rw [Nat.add_comm r c] at hy ⊢
  rw [Tower.reverse P u v hu hy]
  exact ((mem P).mp (above f hv)).2 _ hu

end MRScout.Reduction
#print axioms MRScout.Reduction.quotient
#print axioms MRScout.Reduction.size
#print axioms MRScout.Reduction.annihilate
