import Bridge.TupleResidualForm

/-!
# The bottom of the all-level induction

Reduce the cup test on a locally constant first-kernel cocycle to
the verified Tate annihilator identity on the actual Leaf p model.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology

set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Selmer.SwitchRing.Frame Arithmetic KummerPreimage Primitive
open Selmer.ResidualRows Selmer.Bar Selmer.ContinuousFibre Selmer.FibreSubgroup
open ECPoints.Curve ECPoints.Local.Unramified
open scoped Fin.NatCast ECPoints.Tate

open OAI.NumberTheory.Transcendence Modularity Arith Arith.LocalCoh
open ArithDual ArithDual.Audit
open scoped Fin.CommRing

open Module
namespace Twist.Higher
open TupleLevel
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
  (χ : Additive (GLoc q) →+ Fin p.val)
local notation "A" => localGeom E q
local notation "M" => Tuples p.val A
local notation "L" => level p.val A 1
local notation "I" => Fin p.val
local notation "U" => localU E p q χ
local notation "G" => GLoc q
local notation "K" => Arith.Local.Qpbar q
local notation "J" => rho E p q 1 χ
local notation "b" => unscaled E p q 1
local notation "k" => ZMod p
local notation "V" => Leaf p
local notation "Z" => placeCycles (localRep E p q) (𝓝)
local notation "d" => diagonal E p q χ
local notation "a" => coordinates p

lemma diagonal_kummer (x : Z) :
    Kummer E p q 1 χ (d ∘ x.val) ↔
      (placeBoundaries (localRep E p q) (𝓝)).mkQ x ∈ space E p q χ := by
  rw [principal]
  exact ⟨fun ⟨y,hy⟩ => ⟨y,fun g i => congrFun (congrArg Subtype.val (hy g)) i⟩,
    fun ⟨y,hy⟩ => ⟨y,fun g => Subtype.ext (funext (hy g))⟩⟩

lemma diagonal_cycle (z : G → L) (hz : Regular E p q 1 χ z) :
    ∃ x : Z, d ∘ x.val = z := by
  let y := (d).symm ∘ z
  have hy (g : G) : d (y g) = z g := (d).apply_symm_apply _
  have h0 : LC₁ (𝓝) y := (IsLocallyConstant.iff_eventually_eq _).mp (hz.1.comp (d).symm)
  have h1 : d1 (localRep E p q) y = 0 := by
    funext g h
    change localRep E p q g (y h) - y (g*h) + y g = 0
    apply (d).injective
    rw [map_add,map_sub,diagonal_act,hy,hy,hy,map_zero,hz.2]
    abel
  exact ⟨⟨y,h0,h1⟩,funext hy⟩

lemma diagonal_zero (hp : 3 ≤ p.val) (x y : Z)
    (h : orthogonal E p q 1 χ (d ∘ x.val) (d ∘ y.val)) :
    localPairing E p q a ((placeBoundaries (localRep E p q) (𝓝)).mkQ x) ((placeBoundaries (localRep E p q) (𝓝)).mkQ y) = 0 := by
  obtain ⟨u,hu,hcmp⟩ := diagonal_comparison E p q χ hp
  obtain ⟨c,lc,hc⟩ := h
  let t := cup11 (volume p a) (localRep E p q) x.val y.val
  have hit (g k' : G) :
      c g * (atPrime p q).act g (c k') / c (g*k') = Base.root q p (u * t g k') := by
    have eq := hc g k'
    change _ = (b (d (x.val g)) (J g (d (y.val k')))).toMul at eq
    erw [← diagonal_act,hcmp] at eq
    exact eq
  obtain ⟨z,hz,e⟩ := (atPrime p q).descend_unit c lc (fun g k' => u * t g k') hit
  apply ((scalar_conditions p q).cls_zero
    (localCycle (local_lc E p q) (volume_sim E p q a) x y)).mpr
  refine ⟨fun g => u⁻¹ * z g,?_,?_⟩
  · exact (IsLocallyConstant.iff_eventually_eq _).mp (hz.comp (u⁻¹ * ·))
  · funext g k'
    change localScalar p q g * (u⁻¹ * z k') - u⁻¹ * z (g*k') + u⁻¹ * z g = t g k'
    rw [scalar_at,mul_left_comm,← mul_sub,← mul_add]
    exact (congrArg (u⁻¹ * ·) (e g k')).trans (inv_mul_cancel_left₀ hu _)

lemma base_test (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (hp : 3 ≤ p.val)
    (z : G → L) (hz : Regular E p q 1 χ z) (test : Test E p q 1 χ z) :
    Kummer E p q 1 χ z := by
  obtain ⟨x,rfl⟩ := diagonal_cycle E p q χ z hz
  rw [diagonal_kummer,Twist.self_dual E p q χ a lc hp]
  intro v hv
  obtain ⟨y,rfl⟩ := (placeBoundaries (localRep E p q) (𝓝)).mkQ_surjective v
  exact diagonal_zero E p q χ hp x y (test _ ((diagonal_kummer E p q χ y).mpr hv))

end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.base_test
