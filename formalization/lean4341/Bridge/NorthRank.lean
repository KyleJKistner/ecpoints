import Bridge.NorthCertificate
import Bridge.NorthGeneration
import Bridge.SignedCorank
import Bridge.InertiaTest

/-!
# Rank and point stability from boundedness of the signed Selmer group

One switched pair suffices for the degree and rank comparison. Two give
full inertia at two different primes of good reduction, hence descent of
all points once the ranks agree. This also controls embedded subfields.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate
open Additive Selmer.Primitive
open Selmer Selmer.SwitchRing.Frame.Arithmetic
open MarkedData
open scoped Fin.CommRing

open ECPoints.Stability Signed

/-- Point and corank comparisons both on abstract and on embedded subfields. -/
def Preserved (E : WeierstrassCurve ℚ) [E.IsElliptic] (F : Reduction.Fields) [NumberField F] :
    Prop :=
  AllStable E F ∧ ∀ D : Reduction.Fields, ∀ [NumberField D], D ≤ F →
    Surjective (up (variety E) ℚ D) ∧ CorankTransfer.Stable (variety E) ℚ D

namespace PrimeSwitch
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {ι : Type}
  (α : Additive North.GQ →+ Fin p.val) (B : Pairs E p (retained p α E) ι)

variable [Fintype ι] (use : Uses α B) (e : ι → Fin p.val)

variable (lc : LC₁ (𝓝) (fun g => α (ofMul g)))
local notation "L" => extension α B e
local notation "χₑ" => changed α B e

local notation "C" => Coef.Model.C (Coef.prime p.val)
variable (i : ι) {r : ℕ} (kill : Bounded E p (changed α B e) r)

include lc use kill

include i in
theorem rank_of_bound : rank E ℚ = rank E (L) := by
  have := numberField α B e lc
  have h := rank_of_signed_exponent E p (C) (χₑ) (L)
    (changed_lc α B e lc) (onto α B use e i) (fixing α B e lc) (r := r) kill
  rw [points_rank,points_rank] at h
  exact congrArg Cardinal.toNat h.symm

theorem preserved_of_bound [Nontrivial ι] :
    letI := numberField α B e lc
    Preserved E (L) := by
  have := numberField α B e lc
  have := galois α B e lc
  let i : ι := Classical.arbitrary _
  let σ := MulEquiv.refl Gal((L)/ℚ)
  have h := (Curve.ramified_iff E (L) σ (generates α B use e lc σ)).mpr
    (rank_of_bound α B use e lc i kill)
  refine ⟨h,?_⟩
  intro D _ le
  have hu := (points_onto_iff E (IsScalarTower.toAlgHom ℚ ℚ (L))).mpr h.1.1
  refine ⟨?_,signed_subfields E p (C) (χₑ) (L) (changed_lc α B e lc)
    (onto α B use e i) (fixing α B e lc) (r := r) kill D le⟩
  intro y
  let j := IntermediateField.inclusion le
  obtain ⟨x,hx⟩ := hu ((variety E).map j y)
  refine ⟨x,(variety E).map_injective j ?_⟩
  exact ((variety E).map_comp j (IsScalarTower.toAlgHom ℚ ℚ D) x).symm.trans hx

end PrimeSwitch
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.rank_of_bound
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.preserved_of_bound
