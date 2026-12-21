import Bridge.FirstLabels

/-!
# The integral presentation of the original degree-p character

Evaluate a one-direction switching family at its zero label.
The character need not be surjective.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 260000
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

open ResidualRows SwitchInput Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix Duality
namespace First
open CyclotomicVariety

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (α : Additive North.GQ →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => α (ofMul g))) (odd : 2 < p.val)

local notation "d" => Module.finrank (ZMod p) (tupleSel E p α)

def Presented (K : Coef.Model p.val p.val) (odd : 2 < p.val) : Prop :=
  ∃ Y : Matrix (Fin d) (Fin d) K.A, Yᴴ = -Y ∧ (∀ i j, K.C.π ∣ Y i j) ∧
    ∀ D : CyclotomicVariety.Model E p α,
      letI := D.dualModule K.C odd
      Nonempty (Coker Y ≃ₗ[K.A] (D.variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))

include lc in
theorem presented (hi : (Curve.residual E p).IsIrreducible) :
    Presented E p α (Coef.first p.val) odd := by
  rw [Coef.first_eq]
  obtain ⟨B,_⟩ := Pairs.choose_zero E p (PrimeSwitch.retained_finite p α lc E) Set.finite_empty
    odd hi 1 one_pos (fun _ : Fin 1 => 1) (fun _ => 1)
  obtain ⟨Δ,_,_,all⟩ := geometric_switches E p α lc odd B 0
  have h := all 0
  have eq : PrimeSwitch.changed α B 0 = α := by
    apply AddMonoidHom.ext
    intro x
    change PrimeSwitch.changed α B 0 (ofMul x.toMul) = α (ofMul x.toMul)
    rw [PrimeSwitch.changed_apply α B 0 x.toMul]
    simp
  rw [eq] at h
  exact ⟨_,h.1,h.2.1,h.2.2.2⟩

end First
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.First.presented
