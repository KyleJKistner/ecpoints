import Bridge.NorthRank

/-!
# A common finite test for all fields in an arithmetic family

The matrix is chosen before the switch values. Its specialization at e
presents the absolute signed Selmer dual for the changed character.
A nonzero determinant, or more generally a bound on the cokernel
exponent strictly below the precision, proves point stability over the
corresponding field and all its subfields.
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
include lc odd use

theorem field_test (m : ℕ) (hm : 0 < m) :
    ∃ Δ : Matrix (Fin (rank₀)) (Fin (rank₀)) (Frame.B (C) m ι),
      Δᴴ = -Δ ∧ Δ.map (Frame.ρ (C) hm ι) = 0 ∧ ∀ e : ι → Fin p.val,
      let Yₑ := Δ.map (specialize ((C).reduced_root m) e)
      letI := numberField α B e lc
      Yₑᴴ = -Yₑ ∧ Yₑ.map ((C).residue hm) = 0 ∧
      Presents E p (K) (changed α B e) m Yₑ ∧
      (Yₑ.det ≠ 0 → Preserved E (extension α B e)) ∧
      ((∃ r < m, ∀ y : Coker Yₑ, (C).fJ m ((C).π ^ r) • y = 0) →
        Preserved E (extension α B e)) := by
  have h := joint_switches E p α lc odd B (Classical.arbitrary _)
  obtain ⟨Δ,sk,red,spec⟩ := certificates E p α _ h m hm
  refine ⟨Δ,sk,red,fun e => ⟨(spec e).1,(spec e).2.1,(spec e).2.2.1,?_,?_⟩⟩
  · exact fun hd => preserved_of_bound α B use e lc ((spec e).2.2.2.1 hd)
  · rintro ⟨r,lt,kill⟩
    exact preserved_of_bound α B use e lc (((spec e).2.2.2.2 r lt).mp kill)

/-- No hypothesis on a matrix remains when the residual group vanishes. -/
theorem field_test_zero (h₀ : (rank₀) = 0) (e : ι → Fin p.val) :
    letI := numberField α B e lc
    Preserved E (extension α B e) := by
  have h := joint_switches E p α lc odd B (Classical.arbitrary _)
  exact preserved_of_bound α B use e lc (zero_of_empty E p α _ h h₀ e)

end PrimeSwitch
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.field_test
#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.field_test_zero
