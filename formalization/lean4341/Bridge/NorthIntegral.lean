import Bridge.IntegralCharacters
import Bridge.NorthCertificate

/-!
# A single integral signed presentation of every tuple Selmer dual

The skew-Hermitian matrix is over the full group ring, before any
precision or specialization is selected. The cokernel equivalences
use characters of the infinite groups into OpenAI's ℚₚ/ℤₚ.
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
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (α : Additive North.GQ →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => α (ofMul g)))
  {u : Set Nat.Primes} (hu : u.Finite)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (odd : 2 < p.val)
local notation "K" => Coef.prime p.val
local notation "rank₀" => Module.finrank (ZMod p) (tupleSel E p α)


local notation "C" => Coef.Model.C (Coef.prime p.val)
local notation "G" => Switches ι p.val
local notation "R" => GroupRing (Coef.Model.A (Coef.prime p.val)) (G)
variable (β : (ι → Fin p.val) → Additive North.GQ →+ Fin p.val)

namespace Signed

def Identifies {d : ℕ} (Y : Matrix (Fin d) (Fin d) (Coef.prime p.val).A) : Prop :=
  letI := absoluteModule E p (C)
  letI := Characters.contragredient p.val (K).A (absoluteSel E p α)
  Nonempty (Coker Y ≃ₗ[(K).A] (absoluteSel E p α →+ SAV.Selmer.QpZp p.val))

end Signed

def IntegralFamily (d : ℕ) : Prop :=
  ∃ Δ : Matrix (Fin d) (Fin d) (R), Δᴴ = -Δ ∧ Δ.map (Selmer.SwitchRing.residue (G) (C).ρ) = 0 ∧
    ∀ e : ι → Fin p.val,
      let Y := Δ.map (specialize (C).root e)
      Yᴴ = -Y ∧ (∀ i j, (C).π ∣ Y i j) ∧ Identifies E p (β e) Y

theorem Joint.integral (h : Joint E p α β) : IntegralFamily E p β (rank₀) := by
  choose A sk red spec using fun n => h.2.2 (n+1) (Nat.succ_pos n)
  obtain ⟨Δ,approx⟩ := Adic.approximate (C) A (K).complete
  have skew := approx.skew sk
  have min₀ := approx.minimal red
  refine ⟨Δ,skew,min₀,fun e => ⟨?_,?_,?_⟩⟩
  · ext i j
    rw [conjTranspose_apply,map_apply,← specialize_star _ _ (C).unitary,
      ← conjTranspose_apply,skew,neg_apply,map_neg,neg_apply,map_apply]
  · have comp : (C).ρ.comp (specialize (C).root e) = Selmer.SwitchRing.residue (G) (C).ρ :=
      specialize_comp _ _ ((Nat.irreducible_iff_nat_prime _).mpr p.property) (ZMod.natCast_self p)
    intro i j
    apply ((C).kernel _).mp
    change ((C).ρ.comp (specialize (C).root e)) (Δ i j) = 0
    rw [comp]
    exact congrFun (congrFun min₀ i) j
  · let := absoluteModule E p (C)
    let := Characters.contragredient p.val (K).A (absoluteSel E p (β e))
    exact Adic.Approximates.present e approx (K).complete
      (Characters.separated _ (C) (primary E p (K) (β e)))
      (fun n => (spec n e).2.2)

include lc odd in
theorem integral_switches (B : Pairs E p (PrimeSwitch.retained p α E) ι) (i : ι) :
    IntegralFamily E p (PrimeSwitch.changed α B) (rank₀) :=
  Joint.integral E p α _ (joint_switches E p α lc odd B i)

include lc odd hu in
theorem exists_integral [Nonempty ι] (hi : (Curve.residual E p).IsIrreducible) :
    ∃ β : (ι → Fin p.val) → Additive North.GQ →+ Fin p.val, Injective β ∧
      (∀ q ∈ u, ∀ j : North.GLoc q, ∀ e, β e (ofMul (North.loc q j)) = α (ofMul (North.loc q j))) ∧
      (∀ e, tupleSel E p (β e) = tupleSel E p α) ∧ IntegralFamily E p β (rank₀) := by
  obtain ⟨γ,inj,loc,h⟩ := exists_joint E p α lc hu (ι := ι) odd hi
  exact ⟨γ,inj,loc,h.1,Joint.integral E p α γ h⟩

end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.Joint.integral
#print axioms ECPoints.Global.NorthBridge.integral_switches
#print axioms ECPoints.Global.NorthBridge.exists_integral
