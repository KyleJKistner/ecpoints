import Bridge.NorthMatrices
import Bridge.NorthDeterminant
import Bridge.NorthAdmissibleFields

/-!
# Finite matrices for the arithmetic Selmer groups of prime switches

For every precision the family has one common group-ring matrix.
Its specializations are skew-Hermitian, vanish modulo the uniformizer,
and present the absolute Selmer duals modulo the same precision.
The matrix size is the residual dimension of the original character.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

open Additive Selmer.Primitive

open Selmer.SwitchRing.Frame.Arithmetic

open Selmer KummerPreimage Signed


open ResidualRows SwitchInput
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (α : Additive North.GQ →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => α (ofMul g)))
  {u : Set Nat.Primes} (hu : u.Finite)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (odd : 2 < p.val)
local notation "K" => Coef.prime p.val
local notation "rank₀" => Module.finrank (ZMod p) (tupleSel E p α)

def Joint (β : (ι → Fin p.val) → Additive North.GQ →+ Fin p.val) : Prop :=
  (∀ e, tupleSel E p (β e) = tupleSel E p α) ∧ Finite (tupleSel E p α) ∧
    ∀ m : ℕ, ∀ hm : 0 < m, Matrices E p (K) β hm (rank₀)

theorem joint_of_levels (D : SwitchInput E p ι)
    (β : (ι → Fin p.val) → Additive North.GQ →+ Fin p.val)
    (eq : ∀ e, specializations E p D e = β e)
    (same : ∀ e, tupleSel E p (β e) = tupleSel E p α)
    (fin : Finite (tupleSel E p α))
    (iso : Nonempty (GlobalSelmer (residualDiagram E p D (K)) ≃ₗ[ZMod p] tupleSel E p α))
    (assembly : AllLevels E p D odd) : Joint E p α β := by
  refine ⟨same,fin,?_⟩
  intro m hm
  obtain ⟨e⟩ := iso
  rw [← funext eq,← e.finrank_eq]
  have bound : m ≤ (p.val-1)*(m+1) :=
    (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ (by omega))
  exact matrix_of_assembly E p D odd (K) hm m bound (assembly m hm m bound)

include lc odd in
/-- The prime-switch input only needs matching at the retained primes.
No irreducibility hypothesis is needed once the pairs are given. -/
theorem joint_switches (B : Pairs E p (PrimeSwitch.retained p α E) ι) (i : ι) :
    Joint E p α (PrimeSwitch.changed α B) := by
  obtain ⟨eq,same,fin,iso,assembly⟩ := PrimeSwitch.simultaneous α lc B odd i
  exact joint_of_levels E p α odd _ _ eq same fin iso assembly

include lc odd hu in
/-- The family can also be constructed starting from the character
alone, with the requested local restrictions held fixed. -/
theorem exists_joint [Nonempty ι] (hi : (Curve.residual E p).IsIrreducible) :
    ∃ β : (ι → Fin p.val) → Additive North.GQ →+ Fin p.val, Injective β ∧
      (∀ q ∈ u, ∀ j : North.GLoc q, ∀ e, β e (ofMul (North.loc q j)) = α (ofMul (North.loc q j))) ∧
      Joint E p α β := by
  obtain ⟨D,_,inj,locs,same,fin,iso,assembly⟩ :=
    absolute_family E p α lc hu (ι := ι) odd hi
  exact ⟨_,inj,locs,joint_of_levels E p α odd D _ (fun _ => rfl) same fin iso assembly⟩

end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.joint_switches
#print axioms ECPoints.Global.NorthBridge.exists_joint
