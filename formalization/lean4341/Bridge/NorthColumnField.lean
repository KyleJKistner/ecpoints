import Bridge.NorthColumnSwitch
import Bridge.NorthFieldTest

/-!
# Field certificates from the matrix used for prescription

This identifies the size of the chosen comparison matrix, and
applies NorthFieldTest's two criteria to exactly that matrix.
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

open ResidualRows SwitchInput Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix Duality
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (α : Additive North.GQ →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => α (ofMul g)))

variable {ι : Type} [Fintype ι] [DecidableEq ι] (odd : 2 < p.val)
local notation "K" => Coef.prime p.val
local notation "rank₀" => Module.finrank (ZMod p) (tupleSel E p α)

local notation "C" => Coef.Model.C (Coef.prime p.val)

namespace PrimeSwitch
variable (B : Pairs E p (retained p α E) ι) (use : Uses α B) [Nontrivial ι]

attribute [local instance] SwitchInput.fs
variable (i : ι) {m : ℕ} (hm : 0 < m)
local notation "D" => input α lc B i
local notation "Y" => prescriptionSample α lc B i odd (Coef.prime p.val) hm

include odd in
omit [Nontrivial ι] in
theorem size :
    Module.finrank (ZMod p) (GlobalSelmer (SwitchInput.residualDiagram E p (D) (K))) =
      rank₀ := by
  obtain ⟨_,_,_,⟨e⟩,_⟩ := simultaneous α lc B odd i
  exact e.finrank_eq

include use in
theorem chosen_field (e : ι → Fin p.val) :
    let Yₑ := (Y).Δ.map (specialize ((C).reduced_root m) e)
    letI := numberField α B e lc
    (Yₑ.det ≠ 0 → Preserved E (extension α B e)) ∧
    ((∃ r < m, ∀ y : Coker Yₑ, (C).fJ m ((C).π ^ r) • y = 0) →
      Preserved E (extension α B e)) := by
  have pr := (specializes α lc B i odd (K) hm e).2.2
  constructor
  · intro hd
    exact preserved_of_bound α B use e lc (det_nonzero E p (K) (changed α B e) _ pr hm hd)
  · rintro ⟨r,hr,kill⟩
    exact preserved_of_bound α B use e lc
      ((Signed.exponent E p (K) (changed α B e) _ pr hr).mp kill)

end PrimeSwitch
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.size
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.chosen_field
