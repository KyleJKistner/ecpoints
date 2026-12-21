import Bridge.PowerLocalEffective
import Bridge.PowerSites

/-!
# Ordinary columns in the restricted global quotient

The geometric chart uses the p-adic tower over the quotient unramified
outside the support. Its chosen basis need only agree with the absolute
basis on p-torsion. All comparisons below are made in those coordinates.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 200000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL North Gal
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global (Prime.Marks Prime.loc)
open ECPoints.Global.NorthBridge
open Selmer Cyclo KummerPreimage KummerControl Primitive
open Selmer.SwitchRing Selmer.SwitchRing.Frame
open Selmer.SwitchRing.Frame.Arithmetic (TateData baseline)
open ECPoints.PrimePowerSwitch
open scoped Matrix Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  (K : Coef.Model p.val (p.val^(d+1)))
  (χ : Additive (GKS (supQ s)) →+ Fin (p.val^(d+1)))
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (q : Nat.Primes)

local notation "D₀" => tateData E p hp good
local notation "j" => Global.Prime.loc point s q
local notation "A" => Higher.matrix E p d hp good K χ
local notation "C" => K.C
local notation "c" => coefficient (D₀) (C) K.complete
local notation "Z" => matrices (TateData.action (D₀)) (TateData.basis (D₀))
local notation "B" => baseMatrices (TateData.action (D₀)) (TateData.basis (D₀)) (c)
local notation "L" => MonoidHom.comp (integral (A)) (j)
local notation "R" => MonoidHom.comp (Frame.action (A) (Data.ρ (C))) (j)

abbrev inflated : Additive North.GQ →+ Fin (p.val^(d+1)) :=
  χ.comp (MonoidHom.toAdditive (π s))

local notation "η" => inflated p d χ

include lc in
theorem inflated_lc : LC₁ (𝓝) (fun g => (η) (.ofMul g)) :=
  fun g => ((π_continuous s).tendsto g).eventually (lc _)

theorem quotient_action (g : GLoc q) (x : Two → K.A) :
    (L) g x = star (C).u ^ label q (η) g • ((B) ((j) g) *ᵥ x) := by
  change integral (baseline (C) χ (B)) ((j) g) x =
    star (C).u ^ (χ (.ofMul (π s (North.loc q g)))).val • _
  rw [loc_square,signed_action]

theorem quotient_residual (g : GLoc q) (x : Two → ZMod p) :
    (R) g x = (Tate.rep E p).bar.rho (North.loc q g) *ᵥ x := by
  rw [Higher.local_rep]
  rfl

theorem quotient_bar (g : GLoc q) :
    PadicInt.toZMod.mapMatrix ((Z) ((j) g)) = (Tate.rep E p).bar.rho (North.loc q g) := by
  let K₀ := Coef.standard p.val 0
  let χ₀ : Additive (GKS (supQ s)) →+ Fin (p.val^(0+1)) := 0
  apply Matrix.ext_of_mulVec_single
  intro i
  have h := quotient_residual E p 0 hp good K₀ χ₀ q g (Pi.single i 1)
  change (1 : ZMod p) • (reduce (Higher.matrix E p 0 hp good K₀ χ₀)
    K₀.C.ρ ((j) g) *ᵥ Pi.single i 1) = _ at h
  rw [one_smul,Higher.reduction] at h
  exact h

variable (hne : q ≠ p) (hq : Ramification.Good E q)

include hne hq in
theorem quotient_inertia (g : GLoc q) (hg : g ∈ inertia q) (x : (D₀).T) :
    (D₀).action ((j) g) x = x := by
  obtain ⟨W,hW,hgood⟩ := hq
  obtain ⟨r,hi,_,hr⟩ := Reduction.reduce_both hW
  apply sub_eq_zero.mp
  apply (D₀).tower.separate
  intro m
  rw [map_sub,sub_eq_zero,(D₀).tower.act]
  apply Subtype.ext
  rw [geomAction_loc]
  apply sub_eq_zero.mp
  apply hi _ (p.val^m) (fun h => hne (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp (q.property.dvd_of_dvd_pow h))))
  · have ht := congrArg Subtype.val ((D₀).tower.killed m x)
    rw [lift_phi_pow, Tate.power] at ht
    rw [smul_sub,← map_nsmul,ht]
    exact sub_eq_zero.mpr (map_zero (Tate.act E (North.loc q g)))
  · rw [map_sub]
    exact sub_eq_zero.mpr (hr g hg _)

include hne hq in
theorem quotient_scalar (g : GLoc q) (hg : g ∈ inertia q) (x : Two → K.A) :
    (L) g x = star (C).u ^ label q (η) g • x := by
  have h : (Z) ((j) g) = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    change actionColumns (TateData.action (D₀)) (TateData.basis (D₀)) ((j) g) *ᵥ Pi.single i 1 = _
    rw [actionColumns_apply,quotient_inertia E p hp good q hne hq g hg,
      LinearEquiv.symm_apply_apply,Matrix.one_mulVec]
  have he : (B) ((j) g) = 1 := by
    change (c).mapMatrix ((Z) ((j) g)) = 1
    rw [h,map_one]
  rw [quotient_action,he,Matrix.one_mulVec]

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.quotient_bar
#print axioms ECPoints.PowerLocal.quotient_scalar
