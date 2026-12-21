import Bridge.TupleMoment
import Bridge.TuplePairing
import Bridge.ThetaCochain

/-!
# A theta primitive for two cyclic-twist Kummer cocycles

Each pair of coordinates gives a theta comparison term. The local
Galois action translates both indices by the same character. Taking
their product with square-difference weights gives a coboundary for
−2 times the residual Weil cup. No division by the group order occurs.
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

namespace Twist
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
  (χ : Additive (GLoc q) →+ Fin p.val)
local notation "V" => Leaf p
local notation "k" => ZMod p
local notation "I" => Fin p.val
local notation "Z" => placeCycles (localRep E p q) (𝓝)

local notation "jQ" => Rat.castHom (QL q)
local notation "emb" => localEmbed E p q

variable {x y : placeCycles (localRep E p q) (𝓝)} (P : Witness E p q χ x) (Q : Witness E p q χ y)

def pairUnit (g : GLoc q) (i j : I) : (Arith.Local.Qpbar q)ˣ :=
  Theta.compare E p.val jQ (P.point i) (Q.point j) (emb (P.a g i)) (emb (Q.a g j))

def product (g : GLoc q) : (Arith.Local.Qpbar q)ˣ :=
  ∏ i, ∏ j, pairUnit E p q χ P Q g i j ^ weight p i j

lemma product_lc (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) :
    IsLocallyConstant (product E p q χ P Q) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(P.lc lc).eventually_eq g,(Q.lc lc).eventually_eq g] with h hp hq
  unfold product pairUnit
  rw [hp,hq]

lemma transported (g h : GLoc q) (i j : I) :
    (atPrime p q).act g (pairUnit E p q χ P Q h (i - χ (.ofMul g)) (j - χ (.ofMul g))) =
    Theta.compare E p.val jQ (P.point i + emb (P.a g i)) (Q.point j + emb (Q.a g j))
      (emb (localRep E p q g (P.a h (i - χ (.ofMul g)))))
      (emb (localRep E p q g (Q.a h (j - χ (.ofMul g))))) := by
  rw [← P.motion,← Q.motion,embed_action,embed_action]
  apply Units.ext
  exact (Theta.compare_act E p.val (g : QL q →+* QL q)
    (P.point (i - χ (.ofMul g))) (Q.point (j - χ (.ofMul g))) _ _
    (embed_killed E p q _) (embed_killed E p q _)).symm

lemma pair_cup (g h : GLoc q) (i j : I) :
    pairUnit E p q χ P Q g i j *
      (atPrime p q).act g (pairUnit E p q χ P Q h (i - χ (.ofMul g)) (j - χ (.ofMul g))) /
      pairUnit E p q χ P Q (g*h) i j =
    EC.wei (toLocalTorsion E p q (P.a g i))
      (toLocalTorsion E p q (localRep E p q g (Q.a h (j - χ (.ofMul g))))) := by
  rw [transported,pairUnit,pairUnit,P.step,Q.step]
  exact Theta.compare_cup E p.val jQ (local_weil_law E p q) (P.point i) (Q.point j) _ _ _ _
    (embed_killed E p q _) (embed_killed E p q _) (embed_killed E p q _) (embed_killed E p q _)

lemma product_act (g h : GLoc q) :
    (atPrime p q).act g (product E p q χ P Q h) =
      ∏ i, ∏ j, ((atPrime p q).act g
        (pairUnit E p q χ P Q h (i - χ (.ofMul g)) (j - χ (.ofMul g)))) ^ weight p i j := by
  unfold product
  rw [← double_shift (χ (.ofMul g))
    (fun i j => pairUnit E p q χ P Q h i j ^ weight p i j)]
  simp only [weight_shift,map_prod,map_pow]

lemma div_weight {M ι : Type*} [CommGroup M] [Fintype ι]
    (A B C : ι → ι → M) (w : ι → ι → ℕ) :
    (∏ i, ∏ j, A i j ^ w i j) * (∏ i, ∏ j, B i j ^ w i j) /
      (∏ i, ∏ j, C i j ^ w i j) = (∏ i, ∏ j, (A i j * B i j / C i j) ^ w i j) := by
  simp only [div_pow,mul_pow,Finset.prod_div_distrib,Finset.prod_mul_distrib]

lemma char_weight {M ι R : Type*} [CommMonoid M] [Fintype ι] [CommRing R]
    (r : AddChar R M) (f : ι → ι → R) (w : ι → ι → ℕ) :
    (∏ i, ∏ j, r (f i j) ^ w i j) = r (∑ i, ∑ j, w i j • f i j) := by
  simp only [← AddChar.map_nsmul_eq_pow,character_sum]

lemma product_cup (g h : GLoc q) :
    product E p q χ P Q g * (atPrime p q).act g (product E p q χ P Q h) /
      product E p q χ P Q (g*h) =
    ∏ i, ∏ j, (EC.wei (toLocalTorsion E p q (P.a g i))
      (toLocalTorsion E p q (localRep E p q g (Q.a h (j - χ (.ofMul g)))))) ^ weight p i j := by
  rw [product_act]
  refine (div_weight (pairUnit E p q χ P Q g)
    (fun i j => (atPrime p q).act g
      (pairUnit E p q χ P Q h (i - χ (.ofMul g)) (j - χ (.ofMul g))))
    (pairUnit E p q χ P Q (g*h)) (weight p)).trans ?_
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ =>
    congrArg (fun z : (Arith.Local.Qpbar q)ˣ => z ^ weight p i j) (pair_cup E p q χ P Q g h i j)

variable (b : Coordinates p)

lemma product_compare (r : k)
    (hr : ∀ v w : V, EC.wei (toLocalTorsion E p q v) (toLocalTorsion E p q w) =
      Base.root q p (r * (volume p b).pair v w)) (g h : GLoc q) :
    product E p q χ P Q g * (atPrime p q).act g (product E p q χ P Q h) /
      product E p q χ P Q (g*h) =
      Base.root q p ((r * -2) * cup11 (volume p b) (localRep E p q) x.val y.val g h) := by
  rw [product_cup]
  simp only [hr]
  let L := localRep E p q g
  let c := χ (.ofMul g)
  let t := fun j => L (Q.a h (j-c))
  have h0 : ∑ j, t j = 0 := total_shift p c L (Q.total h)
  have h1 : ∑ j, ZMod.finEquiv p.val j • t j = L (y.val h) :=
    (moment_shift p c L (Q.total h)).trans (congrArg L (Q.moment h))
  refine (char_weight (Base.root q p) (fun i j => r * dualMap p b (P.a g i) (t j))
    (weight p)).trans ?_
  apply congrArg (Base.root q p)
  change (∑ i, ∑ j, weight p i j • (r * dualMap p b (P.a g i) (t j))) = _
  rw [weighted_sum p (dualMap p b) r _ _ (P.total g) h0,P.moment,h1]
  rfl

variable (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (hp : 3 ≤ p.val)

include P Q lc hp in
theorem primitive :
    ∃ z, LC₁ (𝓝) z ∧ s1 (localScalar p q) z =
      cup11 (volume p b) (localRep E p q) x.val y.val := by
  obtain ⟨r,hr,hw⟩ := local_weil_coord E p q b
  let d := cup11 (volume p b) (localRep E p q) x.val y.val
  let u := r * -2
  have hu : u ≠ 0 := mul_ne_zero hr (neg_ne_zero.mpr (Frames.two_ne hp))
  obtain ⟨z,hz,e⟩ := (atPrime p q).descend_unit _ (product_lc E p q χ P Q lc)
    (fun g h => u * d g h) (product_compare E p q χ P Q b r hw)
  refine ⟨fun g => u⁻¹ * z g,?_,?_⟩
  · exact (IsLocallyConstant.iff_eventually_eq _).mp (hz.comp (u⁻¹ * ·))
  · funext g h
    change localScalar p q g * (u⁻¹ * z h) - u⁻¹ * z (g*h) + u⁻¹ * z g = d g h
    rw [scalar_at,mul_left_comm,← mul_sub,← mul_add]
    exact (congrArg (u⁻¹ * ·) (e g h)).trans (inv_mul_cancel_left₀ hu _)

include lc hp in
theorem isotropic (v : classesAt E p q) (hv : v ∈ space E p q χ)
    (w : classesAt E p q) (hw : w ∈ space E p q χ) :
    localPairing E p q b v w = 0 := by
  obtain ⟨s,rfl⟩ := (placeBoundaries (localRep E p q) (𝓝)).mkQ_surjective v
  obtain ⟨t,rfl⟩ := (placeBoundaries (localRep E p q) (𝓝)).mkQ_surjective w
  obtain ⟨A⟩ := witness E p q χ s hv
  obtain ⟨B⟩ := witness E p q χ t hw
  exact ((scalar_conditions p q).cls_zero
    (localCycle (local_lc E p q) (volume_sim E p q b) s t)).mpr
      (primitive E p q χ A B b lc hp)

def condition := Local.Points.condition (local_lc E p q) (space E p q χ)

theorem faithful : AtPlace (condition E p q χ) := Local.Points.faithful _ _

theorem image : Pos (condition E p q χ) = space E p q χ :=
  Local.Points.image_condition _ _

include lc hp in
theorem good : (condition E p q χ).Good (volume p b) (localScalar p q) :=
  (condition_good_iff E p q b _).mpr (isotropic E p q χ b lc hp)

include lc hp in
theorem self_dual (v : classesAt E p q) :
    v ∈ space E p q χ ↔ ∀ w ∈ space E p q χ, localPairing E p q b v w = 0 :=
  self_perp E p q b _ (isotropic E p q χ b lc hp) (half E p q χ lc hp) v

end Twist
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.product_compare
#print axioms ECPoints.PadicChart.Twist.primitive
#print axioms ECPoints.PadicChart.Twist.isotropic
#print axioms ECPoints.PadicChart.Twist.good
#print axioms ECPoints.PadicChart.Twist.self_dual
