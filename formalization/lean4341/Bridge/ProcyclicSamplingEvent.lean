import Bridge.ProcyclicSamplingRecord
import Bridge.ProcyclicSamplingLocal

/-!
# Concrete simultaneous zero test over the recording quotient

Any condition on the attained action and abelian values works, even
if the allowed action depends on the abelian coordinates.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {A B ι : Type*} [CommGroup A] [CommGroup B] (χ : GQ →* A)
local notation "L" => residual E p
local notation "V" => Leaf p


variable (z : ι → Cycle E p) (ψ : χ.ker →* B)

def action (g : Recorded E p χ z ψ) : Module.End (ZMod p) (V) :=
  (pack E p χ z ψ g).1.val.1.val
def vals (g : Recorded E p χ z ψ) : ι → V := (pack E p χ z ψ g).2
def zeroTest := Test p (action E p χ z ψ) (vals E p χ z ψ)

theorem zeroTest_qmap (u : χ.ker) :
    zeroTest E p χ z ψ (qmap E p χ z ψ u) ↔ Vanish E p z u.val :=
  readTuple_zero E p z u.val

theorem zeroTest_conj (g h : Recorded E p χ z ψ) :
    zeroTest E p χ z ψ (g*h*g⁻¹) ↔ zeroTest E p χ z ψ h := by
  obtain ⟨u,rfl⟩ := qmap_onto E p χ z ψ g
  obtain ⟨v,rfl⟩ := qmap_onto E p χ z ψ h
  rw [← map_inv,← map_mul,← map_mul,zeroTest_qmap,zeroTest_qmap]
  exact vanish_conj E p z u.val v.val

theorem zeroTest_local (q : Nat.Primes) (hne : q ≠ p) (hq : Ramification.Good E q)
    (hu : ∀ i, restrictAt E p q (classes E p z i) ∈ unramifiedAt E p q)
    (a : GQ) (u : χ.ker) (hf : u.val = a * loc q (frob q) * a⁻¹) :
    zeroTest E p χ z ψ (qmap E p χ z ψ u) ↔
      ∀ i, restrictAt E p q (classes E p z i) = 0 := by
  rw [zeroTest_qmap,hf,localization_test E p q z hne hq hu]

variable (P : Module.End (ZMod p) (Leaf p) → B → Prop)

def event (g : Recorded E p χ z ψ) : Prop := P (action E p χ z ψ g) g.val.2

theorem event_qmap (u : χ.ker) :
    event E p χ z ψ P (qmap E p χ z ψ u) ↔ P ((L) u.val) (ψ u) := Iff.rfl

variable [Fintype ι] [Finite ψ.range] (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hz : LinearIndependent (ZMod p) (classes E p z))
    (d : ℕ) (hw : ∀ u : χ.ker, P (residual E p u.val) (ψ u) →
      width p (residual E p u.val) = d)
include hp hi hz hw

theorem event_count :
    Nat.card {g // event E p χ z ψ P g} = p.val ^ (d * Fintype.card ι) *
      Nat.card {g // event E p χ z ψ P g ∧ zeroTest E p χ z ψ g} := by
  let _ := recorded_finite E p χ z ψ
  refine width_count E p χ hp hi z hz ψ (qmap E p χ z ψ) (qmap_onto E p χ z ψ)
    (event E p χ z ψ P) ?_ (action E p χ z ψ) (fun _ _ => rfl)
    (vals E p χ z ψ) (fun _ _ => rfl) d ?_
  · intro u v h e
    rw [event_qmap,event_qmap,h,e]
  · intro g hg
    obtain ⟨u,rfl⟩ := qmap_onto E p χ z ψ g
    exact hw u hg

theorem pair_event_count (h₂ : Fintype.card ι = 2) :
    Nat.card {g // event E p χ z ψ P g} = p.val ^ (2 * d) *
      Nat.card {g // event E p χ z ψ P g ∧ zeroTest E p χ z ψ g} := by
  simpa only [h₂,mul_comm d 2] using event_count E p χ z ψ P hp hi hz d hw

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.zeroTest_qmap
#print axioms ECPoints.Curve.Sampling.zeroTest_conj
#print axioms ECPoints.Curve.Sampling.zeroTest_local
#print axioms ECPoints.Curve.Sampling.event_count
#print axioms ECPoints.Curve.Sampling.pair_event_count
