import Bridge.ProcyclicTiltFields

/-!
# A fixed comparison row supporting many marks

Only the exterior set and its inertia types, and the ordered types of
the insulated positions, must be shared. Each original mark can use
its own mask, list of actual selected primes and observed labels.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ)
    (π : G →* Sampling.Cyclic p (d+1))

local notation "M" => Sampling.Cyclic p (d+1)

open ECPoints.Conductor ECPoints.Statement ECPoints.Global.NorthBridge
open ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North Module
attribute [local instance] isGalois_fixedField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet) (T : Set Nat.Primes)
   (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)


/-- Quantities shared by the original marks represented by one row. -/
structure FixedRow (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (L : Type) where
  I : PrimeSet
  readout : L ≃ (↥I → Sampling.Cyclic p (d+1))
  C : ↥I → Subgroup G
  active : ∀ q, C q ∈ Margin.active π
  c : ℕ
  t : List (Subgroup G)

namespace FixedRow
variable {p d π} {L : Type} (P : FixedRow p d π L)

def row : Row L :=
  schedule p d π P.readout P.C P.active (fun q => MarkedData.width E p q.val)
    (fun _ => width_le_two E p _) P.c P.t

/-- Exactly the arithmetic data of an observed vector needed by the
rank comparison. The selected primes can vary across the row. -/
structure Observed (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (P : FixedRow p d π L)
    (a : Margin.Mark G) (T : Set Nat.Primes) (l : List Nat.Primes) (x : L) : Prop where
  slots : Slots p d π E S T a.2.val a.1 l
  exterior_eq : P.I = exterior p d π E S T a.2.val hp
  inertia : ∀ q, P.C q = inertiaType a.2.val q.val
  order : P.t = l.map (inertiaType a.2.val)
  read : ∀ q, P.readout x q = π (a.2.val.val (Frob q.val))

variable [Fintype L] (a : Margin.Mark G) (F : Margin.Mark G → ℝ)
    (l : List Nat.Primes) (x : L)

include hG in
theorem bounds (sur : Function.Surjective π)
    (event : 0 < Margin.markedScale a ∧ narrowEvent E p S π F a)
    (obs : Observed E S hp P a T l x)
    (loss : debitCount p d π E S a l ≤ F a)
    (fixed : c₃ E p + S.card * 2 ≤ P.c) (charge : (P.c : ℝ) ≤ F a) :
    (P.row E).load ≤ (P.row E).credit ∧
    base^finrank (ZMod p) (stage E p d (π.comp a.2.val.val) T) ≤ (P.row E).cost x := by
  rcases P with ⟨I,e,C,hc,c,t⟩
  rcases obs with ⟨slots,same,types,order,read⟩
  change I = exterior p d π E S T a.2.val hp at same
  subst I
  change ∀ q, C q = inertiaType a.2.val q.val at types
  have eq := funext types
  subst C
  change t = l.map (inertiaType a.2.val) at order
  subst t
  exact field_bounds p d π E S T hp hG a l F c e sur event slots loss fixed charge x read

end FixedRow

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.FixedRow.row
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.FixedRow.bounds
