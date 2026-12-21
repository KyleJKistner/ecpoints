import Bridge.TupleLower

/-!
# Kummer classes, rotation, and the two adjacent tests

Multiplication by π maps the Kummer condition at level m+1 onto
that at level m by lifting a geometric primitive. Testing against
the included condition descends along π. Testing an included
cocycle descends using the −R translate of each lifted test class.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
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
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes) (m : ℕ)
  (χ : Additive (GLoc q) →+ Fin p.val)
local notation "A" => localGeom E q
local notation "M" => Tuples p.val A
local notation "L" => level p.val A m
local notation "W" => source p.val A m
local notation "N" => period p.val m
local notation "jQ" => Rat.castHom (QL q)
local notation "eN" => symbol E N jQ
local notation "I" => Fin p.val
local notation "U" => localU E p q χ
local notation "G" => GLoc q
local notation "K" => Arith.Local.Qpbar q
local notation "J" => rho E p q m χ
local notation "b" => unscaled E p q m
local notation "L₁" => level p.val A (m+1)
local notation "W₁" => source p.val A (m+1)
local notation "N₁" => period p.val (m+1)
local notation "J₁" => rho E p q (m+1) χ
local notation "b₁" => unscaled E p q (m+1)

local notation "inc" => (incl : L →+ L₁)
local notation "low" => (lower : L₁ →+ L)
local notation "S" => shift p.val A m

omit [E.IsElliptic] in
lemma incl_rho (g : G) (x : L) : J₁ g (inc x) = inc (J g x) := rfl

omit [E.IsElliptic] in
lemma lower_rho (g : G) (x : L₁) : J g (low x) = low (J₁ g x) :=
  Subtype.ext (map_pi (U g) (commute _ _ g) _)

omit [E.IsElliptic] in
lemma shift_rho (g : G) (x : L) : J g (S x) = S (J g x) :=
  Subtype.ext (commute _ _ g x.val)

omit [E.IsElliptic] in
lemma negative_rho (g : G) (x : L) : J g ((-S) x) = (-S) (J g x) :=
  (map_neg (J g) (S x)).trans (congrArg Neg.neg (shift_rho E p q m χ g x))

omit [E.IsElliptic] in
lemma regular_lower {z : G → L₁} (hz : Regular E p q (m+1) χ z) :
    Regular E p q m χ (low ∘ z) := by
  refine ⟨hz.1.comp low,fun g h => ?_⟩
  simp only [Function.comp_apply,hz.2,map_add,lower_rho]

omit [E.IsElliptic] in
lemma regular_incl {z : G → L} (hz : Regular E p q (m+1) χ (inc ∘ z)) :
    Regular E p q m χ z := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [hz.1.eventually_eq g] with h hh
    exact incl_inj hh
  · intro g h
    apply incl_inj
    rw [map_add,← incl_rho]
    exact hz.2 g h

omit [E.IsElliptic] in
lemma kummer_incl (w : G → L) :
    Kummer E p q (m+1) χ (inc ∘ w) ↔ Kummer E p q m χ w := Iff.rfl

omit [E.IsElliptic] in
lemma kummer_neg {w : G → L} (hw : Kummer E p q m χ w) :
    Kummer E p q m χ ((-S) ∘ w) := by
  obtain ⟨x,hx⟩ := hw
  refine ⟨-(rotate p.val A x),fun g => ?_⟩
  change U g (-(rotate p.val A x)) - -(rotate p.val A x) = -(rotate p.val A (w g).val)
  rw [map_neg,← hx,map_sub]
  erw [commute (localAction E q) χ g x]
  abel


lemma kummer_lift {w : G → L} (hw : Kummer E p q m χ w) :
    ∃ v : G → L₁, Kummer E p q (m+1) χ v ∧ low ∘ v = w := by
  obtain ⟨x,hx⟩ := hw
  obtain ⟨y,hy⟩ := onto E p q (Tate.model p).C (Tate.data E p).prime x
  have hi (g : G) : TupleLevel.pi p.val A (U g y - y) = (w g).val := by
    rw [map_sub]
    exact (congrArg₂ (· - ·) ((map_pi (U g) (commute _ _ g) y).symm.trans
      (congrArg (U g) hy)) hy).trans (hx g)
  let v : G → L₁ := fun g => ⟨U g y - y, AddMonoidHom.mem_ker.mpr (by
    erw [pow_succ,mul_apply,hi]
    exact (w g).property)⟩
  exact ⟨v,⟨y,fun _ => rfl⟩,funext fun g => Subtype.ext (hi g)⟩

lemma test_lower {z : G → L₁} (hz : Test E p q (m+1) χ z) :
    Test E p q m χ (low ∘ z) := by
  intro w hw
  have h := hz (inc ∘ w) ((kummer_incl E p q m χ w).mpr hw)
  unfold orthogonal at h
  simp only [Function.comp_apply,incl_rho,lower_right] at h
  exact h

lemma test_incl {z : G → L} (hz : Test E p q (m+1) χ (inc ∘ z)) :
    Test E p q m χ z := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := kummer_lift E p q m χ hw
  have h := hz _ (kummer_neg E p q (m+1) χ hv)
  unfold orthogonal at h
  simp only [Function.comp_apply,negative_rho,lower_left,← lower_rho] at h
  exact h

omit [E.IsElliptic] in
lemma factor_cycle (hm : m ≠ 0) (z : G → L₁) (hz : low ∘ z = 0) :
    ∃ u : G → L, inc ∘ u = z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  let t : G → level p.val A (k+1) := fun g => ⟨(z g).val,AddMonoidHom.mem_ker.mpr (by
    have h : TupleLevel.pi p.val A (z g).val = 0 := congrArg Subtype.val (congrFun hz g)
    erw [pow_succ,mul_apply,h,map_zero])⟩
  exact ⟨t,rfl⟩

end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.test_lower
#print axioms ECPoints.PadicChart.Twist.Higher.test_incl
#print axioms ECPoints.PadicChart.Twist.Higher.factor_cycle
