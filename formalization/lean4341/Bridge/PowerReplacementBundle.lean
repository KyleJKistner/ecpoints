import Bridge.PowerReplacementMargin

/-!
# Arbitrary label coordinates on each prime and inertia row

The complete label vector can be parametrized separately for every
core row. In particular all joint permutations and translations may
depend on all the primes and directions in that row.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support

namespace ArrayData
variable (A : ArrayData E p d m) (D : Orientation)
variable (I : Finset Nat.Primes)
open Assignment (Inputs)

abbrev Packet (p : Nat.Primes) (d m : ℕ) (I : Finset Nat.Primes) :=
  Labels p d m × Inputs p d I

def bundle : A.Survey I ≃ A.Core × Packet p d m I :=
  (Equiv.prodCongr A.separate (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

theorem bundle_weight (x : A.Survey I) :
    A.law I x = Resample.product (Packet p d m I) A.coreWeight (A.bundle I x) := by
  change A.coreWeight (A.core x.1) / Fintype.card (Labels p d m) /
    Fintype.card (Inputs p d I) =
    A.coreWeight (A.core x.1) / Fintype.card (Packet p d m I)
  unfold Packet
  rw [Fintype.card_prod,Nat.cast_mul]
  simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

variable (L : A.Core → Type) [∀ c, Fintype (L c)]
  (σ : ∀ c, L c ≃ Packet p d m I)

def rearrange : (Σ c, L c) ≃ A.Survey I :=
  ((Equiv.sigmaCongrRight σ).trans (Equiv.sigmaEquivProd _ _)).trans (A.bundle I).symm

def inputWeight (x : Σ c, L c) := A.coreWeight x.1 / Fintype.card (L x.1)

theorem rearrange_weight (x : Σ c, L c) :
    A.inputWeight L x = A.law I (A.rearrange I L σ x) := by
  rw [A.bundle_weight,rearrange,Equiv.trans_apply,Equiv.apply_symm_apply]
  rw [inputWeight,Fintype.card_congr (σ x.1)]
  rfl

theorem rearrange_mass (P : A.Survey I → Prop) :
    mass (A.inputWeight L) (fun x => P (A.rearrange I L σ x)) = mass (A.law I) P := by
  unfold mass
  apply Fintype.sum_equiv (A.rearrange I L σ)
  intro x
  rw [A.rearrange_weight I L σ x]

theorem rearrange_rank (r : ℕ) :
    mass (A.inputWeight L) (fun x => r ≤ A.profileRank D I (A.rearrange I L σ x)) =
      mass (A.law I) (fun y => r ≤ A.profileRank D I y) :=
  A.rearrange_mass I L σ (fun y => r ≤ A.profileRank D I y)

omit [∀ c, Fintype (L c)] in
theorem rearrange_prime (x : Σ c, L c) :
    A.read I (A.rearrange I L σ x) = x.1.1 := rfl

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.rearrange_mass
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.rearrange_rank
