import Bridge.PowerFormula
import Bridge.PowerTransfer
import Bridge.PowerTheta
import Bridge.FiniteChart

/-!
# Kummer orthogonality in a compatible local frame

Scaling a principal reduction by any coefficient leaves it principal.
For each scalar evaluation the actual product theta cochain gives
a coboundary. Transfer gives the finite scalar primitive in the frame.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 155000
namespace ECPoints.Global.PrimitivePair
open Selmer Primitive KummerPreimage Function Filter Topology
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open OAI.NumberTheory.Transcendence Modularity Arith Arith.LocalCoh
open ECPoints.Curve ECPoints.Local.Unramified
open ECPoints.RelativeTwist (kernel Tuples translate)
open ECPoints.PadicChart
open ECPoints.PadicChart.TupleLevel (tor symbol killed symbol_swap weil_law)
open scoped Fin.CommRing Classical ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes) (a m : ℕ)
  (χ : Additive (GLoc q) →+ Fin (p.val^(a+1)))
local notation "A" => localGeom E q
local notation "c" => pow_succ p.val a
local notation "M" => Tuples (kernel (pow_succ p.val a)) (localGeom E q)
local notation "L" => tor (localGeom E q) (p.val^(m+1))
local notation "W" => Tuples (kernel (pow_succ p.val a)) (tor (localGeom E q) (p.val^(m+1)))
local notation "N" => p.val^(m+1)
local notation "jQ" => Rat.castHom (QL q)
local notation "eN" => symbol E (N) jQ
local notation "I" => Fin (p.val^(a+1))
local notation "U" => RelativeTwist.action (kernel (pow_succ p.val a)) (Curve.localAction E q) χ
local notation "G" => GLoc q
local notation "K" => Arith.Local.Qpbar q
local notation "b" => pair (pow_succ p.val a) (eN) m

open Selmer.SwitchRing.Frame
variable {J : Type} [CommRing J] [StarRing J]
  {C : Cyclo.Data J (ZMod p.val) (p.val^(a+1))}
  {R : GLoc q →* Module.End J (Two → J)}
  (Y : Columns (pow_succ p.val a) (localGeom E q) m C)
  (B : Tower C.π R (𝓝)
    (RelativeTwist.action (kernel (pow_succ p.val a)) (Curve.localAction E q) χ))
  (eq : ∀ x, up (pow_succ p.val a) m (Y.τ x) = B.t m x)

include eq in
omit [E.IsElliptic] in
theorem scale (x : G → Two → J) (hx : Principal (U) (B.t m ∘ x)) (s : J) :
    Principal (U) (fun g => B.t m (s • x g)) := by
  refine scalar_induction C Y.digits m
    (fun t => Principal (U) (fun g => B.t m (t • x g))) ?_ ?_ ?_ ?_ s
  · simp only [one_smul]
    exact hx
  · rintro t u ⟨P,hP⟩ ⟨Q,hQ⟩
    refine ⟨P-Q,funext fun g => ?_⟩
    change (U) g (P-Q) - (P-Q) = _
    rw [map_sub,sub_smul,map_sub]
    refine Eq.trans ?_ (congrArg₂ (· - ·) (congrFun hP g) (congrFun hQ g))
    change _ = ((U) g P - P) - ((U) g Q - Q)
    abel
  · rintro t ⟨P,hP⟩
    refine ⟨translate (kernel (c)) 1 P,funext fun g => ?_⟩
    change (U) g (translate (kernel (c)) 1 P) - _ = _
    rw [mul_smul,← eq,Y.root,up_shift,eq,RelativeTwist.commute,← map_sub]
    exact congrArg _ (congrFun hP g)
  · intro t
    refine ⟨0,funext fun g => ?_⟩
    change (U) g 0 - 0 = _
    rw [mul_smul,← eq,Y.vanish,map_zero,map_zero,sub_zero]

lemma alternating (x : L) : (eN) x x = 0 :=
  congrArg Additive.ofMul ((weil_law _).self (TupleLevel.toTorsion E _ _ x))

include eq in
lemma exact_symbol (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))
    (x y : G → Two → J) (hx : Principal (U) (B.t m ∘ x)) (hy : Principal (U) (B.t m ∘ y)) :
    Twist.Higher.Coboundary p q
      (fun g h => (Y.char (eN) (C.fJ m ((form J).pair (x g) (R g (y h))))).toMul) := by
  have kill (v) : (pi (c) ^ m) (B.t m v) = 0 := (eq v) ▸ Y.killed v
  obtain ⟨P,hP⟩ := lift_of_kummer E p q a m χ hx (fun g => kill _)
  obtain ⟨Q,hQ⟩ := lift_of_kummer E p q a m χ hy (fun g => kill _)
  obtain ⟨u,hu,act⟩ := isotropic E p q a m χ P Q lc
  refine ⟨u,hu,fun g h => (act g h).trans (congrArg Additive.toMul ?_)⟩
  apply Y.formula (eN) (alternating E p q m) (symbol_swap E _ _)
  · exact up_inj (c) m ((hP g).trans (eq _).symm)
  · apply up_inj (c) m
    rw [move_H,hQ,eq,B.act]
    rfl

include eq in
theorem at_level (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))
    (ψ : G →* J) (agree : ∀ g, C.fJ m (ψ g) = ↑(Twist.Higher.omega p q m g).val)
    (perfect : Bijective (TupleLevel.Coeff.translate (Y.char (eN)))) :
    FiniteChart.At B (form J) ψ m (C.fJ m) := by
  intro x y hx hy
  let v (g h : G) := C.fJ m ((form J).pair (x.val g) (R g (y.val h)))
  have eval (s : C.R m) : Twist.Higher.Coboundary p q
      (fun g h => (Y.char (eN) (s * v g h)).toMul) := by
    obtain ⟨t,rfl⟩ := C.onto m s
    have hh := exact_symbol E p q a m χ Y B eq lc (fun g => t • x.val g) y.val
      (scale E p q a m χ Y B eq x.val hx t) hy
    simpa only [v,(form J).smul,map_mul] using hh
  obtain ⟨v₀,hv,form₀⟩ := transfer p q m (ring_annihilator p m C)
    ((C.fJ m).toMonoidHom.comp ψ) agree _ perfect v eval
  exact ⟨v₀,(IsLocallyConstant.iff_eventually_eq _).mp hv,form₀⟩

end ECPoints.Global.PrimitivePair

#print axioms ECPoints.Global.PrimitivePair.scale
#print axioms ECPoints.Global.PrimitivePair.exact_symbol
#print axioms ECPoints.Global.PrimitivePair.at_level
