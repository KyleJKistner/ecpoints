import Bridge.RelativePrimitive
import Bridge.LocalTwistTuples

/-!
# Blocks of the primitive lattice

The ordinary coordinates are indexed by residue classes mod q and
one further digit. Grouping terms in that order works over arbitrary
abelian groups, in particular over torsion coefficients.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5100
namespace ECPoints.RelativeTwist
open Selmer KummerPreimage ECPoints.PadicChart
open scoped Fin.CommRing Classical
variable {p q N : ℕ} [NeZero N] [NeZero q] (h : N = q*p)
local notation "B" => kernel h
local notation "T" => Selmer.SwitchRing.Frame.Arithmetic.Tuples

def blockIndex : Fin q × Fin p ≃ Fin N :=
  ((Equiv.prodComm _ _).trans finProdFinEquiv).trans (finCongr ((mul_comm p q).trans h.symm))

theorem block_apply (i : Fin q) (j : Fin p) :
    blockIndex h (i,j) = (i.val : Fin N) + (kernelIndex h j).val := by
  rw [kernel_val,← Nat.cast_add]
  exact (Fin.cast_val_eq_self (blockIndex h (i,j))).symm

variable {A : Type} [AddCommGroup A]

theorem block_trace (x : Fin N → A) (i : Fin q) :
    ∑ j : Fin p, x (blockIndex h (i,j)) = trace (B) x i.val := by
  simp only [block_apply]
  exact Equiv.sum_comp (kernelIndex h) (fun b : B => x (i.val+b.val))

theorem block_iff (x : Fin N → A) :
    x ∈ normZero (B) A ↔ ∀ i : Fin q, ∑ j : Fin p, x (blockIndex h (i,j)) = 0 := by
  constructor
  · exact fun hx i => (block_trace h x i).trans (hx _)
  · intro hx i
    obtain ⟨⟨i,j⟩,rfl⟩ := (blockIndex h).surjective i
    change trace (B) x (blockIndex h (i,j)) = 0
    rw [block_apply,trace_add,← block_trace h x i,hx]


def block (x : Tuples (B) A) (i : Fin q) : (T) p A :=
  ⟨fun j => x.val (blockIndex h (i,j)),(block_iff h x.val).mp x.property i⟩

def blocks : Tuples (B) A ≃+ (Fin q → (T) p A) where
  toFun := block h
  invFun x := ⟨fun i => (x ((blockIndex h).symm i).1).val ((blockIndex h).symm i).2,
    (block_iff h _).mpr fun i => by
      simp only [Equiv.symm_apply_apply]
      exact (x i).property⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact congrArg x.val ((blockIndex h).apply_symm_apply i)
  right_inv x := by
    funext i
    apply Subtype.ext
    funext j
    change (x ((blockIndex h).symm (blockIndex h (i,j))).1).val
      ((blockIndex h).symm (blockIndex h (i,j))).2 = _
    rw [Equiv.symm_apply_apply]
  map_add' _ _ := rfl

def tails [NeZero p] : Tuples (B) A ≃+ (Fin q → Fin (p-1) → A) :=
  (blocks h).trans (AddEquiv.piCongrRight fun _ => Twist.tailEquiv p A)

def ambient : Tuples (B) A →+ (T) N A := AddMonoidHom.mk'
  (fun x => ⟨x.val,by
    change ∑ i, x.val i = 0
    rw [← Equiv.sum_comp (blockIndex h) x.val,Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun i _ => (block_iff h _).mp x.property i⟩)
  (fun _ _ => rfl)

theorem ambient_val (x : Tuples (B) A) : (ambient h x).val = x.val := rfl

theorem ambient_inj : Function.Injective (ambient (A := A) h) :=
  fun _ _ he => Subtype.ext (congrArg (fun y : (T) N A => y.val) he)

end ECPoints.RelativeTwist

#print axioms ECPoints.RelativeTwist.tails
#print axioms ECPoints.RelativeTwist.ambient_inj
