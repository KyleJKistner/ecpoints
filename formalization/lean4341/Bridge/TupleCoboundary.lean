import Bridge.TupleGalois

/-!
# Detecting a trivial cup at a finite twist level

Work first with the unscaled pairing. The test for triviality is a
continuous multiplicative coboundary in geometric units. Hilbert 90
changes its primitive to take values in the required roots of unity.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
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

def unscaled : L →+ L →+ Additive (QL q)ˣ :=
  form eN (symbol_swap E N jQ) (divide_tuple E p q)

local notation "b" => unscaled E p q m

theorem source_formula (x y : W) :
    (b (TupleLevel.project x) (TupleLevel.project y)).toMul =
      ∏ i, (eN (x.val i) ((D p.val _ m y).val i)).toMul :=
  (congrArg Additive.toMul
    (form_project eN (symbol_swap E N jQ) (divide_tuple E p q) x y)).trans
      (toMul_sum Finset.univ (fun i => eN (x.val i) ((D p.val _ m y).val i)))

theorem unscaled_perfect : Function.Bijective b := by
  have := finite E p q m
  apply perfect_of_separates
  exact left_separates eN (symbol_swap E N jQ) (divide_tuple E p q) (symbol_detect E N jQ)

theorem unscaled_pow (x y : L) : (b x y).toMul ^ N = 1 := by
  obtain ⟨u,rfl⟩ := project_surjective (divide_tuple E p q) x
  obtain ⟨v,rfl⟩ := project_surjective (divide_tuple E p q) y
  rw [source_formula,← Finset.prod_pow]
  exact Finset.prod_eq_one fun _ _ => symbol_pow E N jQ _ _

def Kummer (z : G → L) : Prop := ∃ x : M, ∀ g, U g x - x = (z g).val

def Regular (z : G → L) : Prop :=
  IsLocallyConstant z ∧ ∀ g h, z (g*h) = z g + J g (z h)

def Coboundary (d : G → G → Kˣ) : Prop :=
  ∃ c : G → Kˣ, IsLocallyConstant c ∧ ∀ g h, c g * (atPrime p q).act g (c h) / c (g*h) = d g h

def orthogonal (z w : G → L) : Prop :=
  Coboundary p q (fun g h => (b (z g) (J g (w h))).toMul)

def Test (z : G → L) : Prop :=
  ∀ w, Kummer E p q m χ w → orthogonal E p q m χ z w

omit [E.IsElliptic] in
lemma delta_step (x : M) (g h : G) :
    U (g*h) x - x = (U g x - x) + U g (U h x - x) := by
  rw [map_mul,map_sub]
  change U g (U h x) - x = _
  abel

omit [E.IsElliptic] in
lemma regular (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) {z : G → L}
    (hz : Kummer E p q m χ z) : Regular E p q m χ z := by
  obtain ⟨x,hx⟩ := hz
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [orbit E p q χ lc x g] with h hh
    exact Subtype.ext ((hx h).symm.trans ((congrArg (· - x) hh).trans (hx g)))
  · intro g h
    apply Subtype.ext
    change (z (g*h)).val = (z g).val + U g (z h).val
    rw [← hx,← hx,← hx,delta_step]

theorem descend {n : ℕ} (hn : n ≠ 0) {d : G → G → Kˣ}
    (hd : Coboundary p q d) (hk : ∀ g h, d g h ^ n = 1) :
    ∃ c : G → Kˣ, IsLocallyConstant c ∧ (∀ g, c g ^ n = 1) ∧
      ∀ g h, c g * (atPrime p q).act g (c h) / c (g*h) = d g h := by
  obtain ⟨c,lc,hc⟩ := hd
  have power (g h : G) : c (g*h) ^ n = (atPrime p q).act g (c h ^ n) * c g ^ n := by
    have e := hk g h
    rw [← hc,div_pow,mul_pow,div_eq_one] at e
    rw [map_pow,mul_comm]
    exact e.symm
  obtain ⟨u,hu⟩ := (atPrime p q).toBase.h90 (lc.comp (fun x => x ^ n)) power
  obtain ⟨v,hv⟩ : ∃ v : Kˣ, v^n = u := by
    obtain ⟨y,e⟩ := IsAlgClosed.exists_pow_nat_eq u.val (Nat.pos_of_ne_zero hn)
    have h : y ≠ 0 := by rintro rfl; exact u.ne_zero (e.symm.trans (zero_pow hn))
    exact ⟨Units.mk0 y h,Units.ext e⟩
  subst u
  let f (g : G) := c g / ((atPrime p q).act g v / v)
  refine ⟨f,?_,?_,?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [lc.eventually_eq g,((atPrime p q).toBase.lc_act v).eventually_eq g] with h e k
    exact congrArg₂ (· / ·) e (congrArg (· / v) k)
  · intro g
    change (c g / _) ^ n = _
    have h : c g ^ n = _ := hu g
    rw [div_pow,div_pow,← map_pow,h,div_self']
  · intro g h
    rw [← hc]
    simp only [f,map_div,map_mul,MulAut.mul_apply]
    apply Additive.ofMul.injective
    have md (x y : Kˣ) :
        Additive.ofMul (x / y) = Additive.ofMul x - Additive.ofMul y := rfl
    have mm (x y : Kˣ) :
        Additive.ofMul (x * y) = Additive.ofMul x + Additive.ofMul y := rfl
    simp only [md,mm]
    abel


lemma cob_div {d e : G → G → Kˣ} (hd : Coboundary p q d) (he : Coboundary p q e) :
    Coboundary p q (fun g h => d g h / e g h) := by
  obtain ⟨a,ha,ha'⟩ := hd
  obtain ⟨c,hc,hc'⟩ := he
  refine ⟨fun g => a g / c g,?_,?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [ha.eventually_eq g,hc.eventually_eq g] with h h1 h2
    rw [h1,h2]
  · intro g h
    dsimp only
    rw [← ha',← hc',map_div,div_mul_div_comm,div_div_div_comm]

lemma test_sub {z w : G → L} (hz : Test E p q m χ z) (hw : Test E p q m χ w) :
    Test E p q m χ (z-w) := by
  intro y hy
  have h := cob_div p q (hz y hy) (hw y hy)
  unfold orthogonal
  simp only [Pi.sub_apply,map_sub,AddMonoidHom.sub_apply]
  exact h

omit [E.IsElliptic] in
lemma regular_sub {z w : G → L} (hz : Regular E p q m χ z) (hw : Regular E p q m χ w) :
    Regular E p q m χ (z-w) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [hz.1.eventually_eq g,hw.1.eventually_eq g] with h h1 h2
    exact congrArg₂ (· - ·) h1 h2
  · intro g h
    simp only [Pi.sub_apply,hz.2,hw.2,map_sub]
    abel

omit [E.IsElliptic] in
lemma kummer_add {z w : G → L} (hz : Kummer E p q m χ z) (hw : Kummer E p q m χ w) :
    Kummer E p q m χ (z+w) := by
  obtain ⟨x,hx⟩ := hz
  obtain ⟨y,hy⟩ := hw
  refine ⟨x+y,fun g => ?_⟩
  change U g (x+y) - (x+y) = (z g).val + (w g).val
  rw [← hx,← hy,map_add]
  abel

end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.descend
#print axioms ECPoints.PadicChart.Twist.Higher.test_sub
