import Bridge.ProcyclicSchemeDual
import Bridge.NorthExists

/-!
# Simultaneous presentations for actual abelian varieties

For every switch choice, form the image of the deck difference on
the restriction of scalars. The cokernel of the integral specialized
matrix is the character module of its full p-primary Selmer group.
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

open CyclotomicVariety

/-- The universal property holds for any supplied geometric models
with the given labels. Existence is provided by model below. -/
def GeometricFamily (d : ℕ) (odd : 2 < p.val) : Prop :=
  ∃ Δ : Matrix (Fin d) (Fin d) (R), Δᴴ = -Δ ∧
    Δ.map (Selmer.SwitchRing.residue (G) (C).ρ) = 0 ∧
    ∀ e : ι → Fin p.val,
      let Y := Δ.map (specialize (C).root e)
      Yᴴ = -Y ∧ (∀ i j, (C).π ∣ Y i j) ∧
      Nonempty (CyclotomicVariety.Model E p (β e)) ∧
      ∀ D : CyclotomicVariety.Model E p (β e),
        letI := D.dualModule (C) odd
        Nonempty (Coker Y ≃ₗ[(K).A] (D.variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))

theorem geometric_of_integral {d : ℕ} (integ : IntegralFamily E p β d)
    (cont : ∀ e, LC₁ (𝓝) (fun g => β e (ofMul g))) : GeometricFamily E p β d odd := by
  obtain ⟨Δ,sk,red,all⟩ := integ
  refine ⟨Δ,sk,red,fun e => ?_⟩
  obtain ⟨skew,div,h⟩ := all e
  exact ⟨skew,div,⟨CyclotomicVariety.model E p (β e) (cont e)⟩,fun D => D.integral _ h odd⟩

include lc in
theorem geometric_switches (B : Pairs E p (PrimeSwitch.retained p α E) ι) (i : ι) :
    GeometricFamily E p (PrimeSwitch.changed α B) (rank₀) odd :=
  geometric_of_integral E p odd _ (integral_switches E p α lc odd B i)
    (fun e => PrimeSwitch.changed_lc α B e lc)

include lc hu in
theorem exists_geometric [Nonempty ι] (hi : (Curve.residual E p).IsIrreducible) :
    ∃ β : (ι → Fin p.val) → Additive North.GQ →+ Fin p.val, Injective β ∧
      (∀ e, Surjective (β e)) ∧
      (∀ q ∈ u, ∀ j : North.GLoc q, ∀ e, β e (ofMul (North.loc q j)) = α (ofMul (North.loc q j))) ∧
      (∀ e, tupleSel E p (β e) = tupleSel E p α) ∧ GeometricFamily E p β (rank₀) odd := by
  obtain ⟨γ,cont,eq,B,use,locs,_,_⟩ := PrimeSwitch.realize E p α lc hu (ι := ι) odd hi 1 one_pos
  let i : ι := Classical.arbitrary _
  have h := joint_switches E p γ cont odd B i
  refine ⟨_,PrimeSwitch.changed_injective γ B use,fun e => PrimeSwitch.onto γ B use e i,
    locs,fun e => (h.1 e).trans eq,?_⟩
  rw [← eq]
  exact geometric_switches E p γ cont odd B i

end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.geometric_switches
#print axioms ECPoints.Global.NorthBridge.exists_geometric
