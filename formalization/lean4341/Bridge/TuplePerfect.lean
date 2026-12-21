import Bridge.TupleWeil
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# Cardinality and perfectness of the finite twist pairing

For [π^m] the geometric kernel has order p^(2m). The pairing
induces an isomorphism with the full character group into geometric
units, using finite abelian duality over the algebraic closure.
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
namespace TupleLevel

section Size
variable {A : Type*} [AddCommGroup A] (f : AddMonoid.End A)

lemma power_card (hf : Function.Surjective f) (m : ℕ) :
    Nat.card (f ^ m).ker = Nat.card f.ker ^ m := by
  induction m with
  | zero =>
    have h : Subsingleton (f ^ 0).ker := by
      rw [pow_zero]
      exact ⟨fun x y => Subtype.ext (Eq.trans
        (show x.val = 0 from x.property) (show y.val = 0 from y.property).symm)⟩
    rw [pow_zero (Nat.card _),Nat.card_eq_one_iff_unique]
    exact ⟨h,⟨0⟩⟩
  | succ m ih =>
    let g : (f ^ (m+1)).ker →+ (f ^ m).ker :=
      (f.comp (f ^ (m+1)).ker.subtype).codRestrict _ fun x => by
        apply AddMonoidHom.mem_ker.mpr
        change (f ^ m) (f x.val) = 0
        rw [← mul_apply,← pow_succ]
        exact x.property
    have gs : Function.Surjective g := by
      intro y
      obtain ⟨x,hx⟩ := hf y.val
      have h0 : (f ^ (m+1)) x = 0 := by rw [pow_succ,mul_apply,hx]; exact y.property
      exact ⟨⟨x,h0⟩,Subtype.ext hx⟩
    let u : g.ker → f.ker := fun x =>
      ⟨x.val.val,congrArg Subtype.val (show g x.val = 0 from x.property)⟩
    have ub : Function.Bijective u := by
      constructor
      · exact fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => z.val) h))
      · intro x
        have hx : (f ^ (m+1)) x.val = 0 := by
          rw [pow_succ,mul_apply,show f x.val = 0 from x.property,map_zero]
        exact ⟨⟨⟨x.val,hx⟩,AddMonoidHom.mem_ker.mpr (Subtype.ext x.property)⟩,rfl⟩
    rw [Index.card_onto g gs,Nat.card_congr (Equiv.ofBijective u ub),ih,pow_succ']
end Size

lemma perfect_of_separates {A K : Type*} [AddCommGroup A] [Finite A] [Field K]
    [IsAlgClosed K] [CharZero K] (b : A →+ A →+ Additive Kˣ)
    (h : ∀ x, (∀ y, b x y = 0) → x = 0) : Function.Bijective b := by
  have hc : Nat.card (A →+ Additive Kˣ) = Nat.card A :=
    (Nat.card_congr AddMonoidHom.toMultiplicativeLeft).trans
      ((CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative A) K).trans
        (Nat.card_congr Multiplicative.toAdd))
  have : Finite (A →+ Additive Kˣ) := Nat.finite_of_card_ne_zero (by rw [hc]; exact Nat.card_pos.ne')
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,hc.symm⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact h x (fun y => by rw [hx]; rfl)

end TupleLevel

namespace Twist.Higher
open TupleLevel
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes) (m : ℕ)
local notation "A" => localGeom E q
local notation "L" => level p.val A m
local notation "W" => source p.val A m
local notation "N" => period p.val m
local notation "jQ" => Rat.castHom (QL q)
local notation "eN" => symbol E N jQ

theorem kernel_card : Nat.card (phi E p q).ker = p.val^2 := by
  let d := diag E p q 0
  let u : Leaf p → (phi E p q).ker := fun v => ⟨d.i v,by
    apply AddMonoidHom.mem_ker.mpr
    exact Subtype.ext (funext fun _ => sub_self _)⟩
  have hu : Function.Bijective u := by
    constructor
    · exact fun x y h => d.injective (congrArg Subtype.val h)
    · intro x
      obtain ⟨v,hv⟩ := full E p q 0 (Tate.model p).C (Tate.data E p).prime x.val x.property
      exact ⟨v,Subtype.ext hv⟩
  rw [← Nat.card_congr (Equiv.ofBijective u hu)]
  change Nat.card (Fin 2 → ZMod p.val) = _
  simp

theorem card : Nat.card L = p.val^(2*m) := by
  change Nat.card (phi E p q ^ m).ker = _
  rw [power_card _ (onto E p q (Tate.model p).C (Tate.data E p).prime),kernel_card,pow_mul]

theorem finite : Finite L :=
  Nat.finite_of_card_ne_zero (by rw [card]; exact pow_ne_zero _ p.property.ne_zero)

def pairing : L →+ L →+ Additive (QL q)ˣ :=
  normalized eN (symbol_swap E N jQ) (divide_tuple E p q) (halfStep p.val m)

theorem perfect : Function.Bijective (pairing E p q m) := by
  have := finite E p q m
  apply perfect_of_separates
  exact normalized_left eN (symbol_swap E N jQ) (divide_tuple E p q)
    (symbol_detect E N jQ) (halfStep p.val m)

theorem perfect_flip : Function.Bijective (pairing E p q m).flip := by
  have := finite E p q m
  apply perfect_of_separates
  exact normalized_right eN (symbol_swap E N jQ) (divide_tuple E p q)
    (symbol_detect E N jQ) (halfStep p.val m)

theorem rotate_invariant (x y : L) :
    pairing E p q m (shift p.val A m x) (shift p.val A m y) = pairing E p q m x y :=
  normalized_shift eN (symbol_swap E N jQ) (divide_tuple E p q) _ x y

theorem symmetric (hp : Odd p.val) (hm : Even m) (x y : L) :
    pairing E p q m x y = pairing E p q m y x :=
  even_symmetric eN (symbol_swap E N jQ) (divide_tuple E p q) hp hm x y

theorem skew (hp : Odd p.val) (hm : Odd m) (x y : L) :
    pairing E p q m x y = -pairing E p q m y x :=
  odd_skew eN (symbol_swap E N jQ) (divide_tuple E p q) hp hm x y

def polar {B : Type*} [AddCommGroup B] (m : ℕ) : AddMonoid.End (Tuples p.val B) :=
  D p.val B m * rotate p.val B ^ halfStep p.val m

lemma polar_map {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (u : Tuples p.val B →+ Tuples p.val C)
    (h : ∀ x, u (rotate p.val B x) = rotate p.val C (u x)) (x : Tuples p.val B) :
    u (polar p m x) = polar p m (u x) :=
  (map_D u h m _).trans (congrArg (D p.val C m) (pow_map u h _ _))

lemma on_source (x y : W) :
    (pairing E p q m (TupleLevel.project x) (TupleLevel.project y)).toMul =
      ∏ i, (eN (x.val i) ((polar p m y).val i)).toMul := by
  let F := form eN (symbol_swap E N jQ) (divide_tuple E p q)
  have h : pairing E p q m (TupleLevel.project x) (TupleLevel.project y) =
      raw p.val eN m x ((rotate p.val _ ^ halfStep p.val m) y) :=
    (congrArg (F (TupleLevel.project x)) (shift_pow_project y (halfStep p.val m))).trans
      (form_project eN (symbol_swap E N jQ) (divide_tuple E p q) x _)
  exact (congrArg Additive.toMul h).trans (toMul_sum Finset.univ
    (fun i => eN (x.val i) ((polar p m y).val i)))

theorem power_one (x y : L) : (pairing E p q m x y).toMul ^ N = 1 := by
  obtain ⟨u,rfl⟩ := project_surjective (divide_tuple E p q) x
  obtain ⟨v,rfl⟩ := project_surjective (divide_tuple E p q) y
  rw [on_source,← Finset.prod_pow]
  exact Finset.prod_eq_one fun _ _ => symbol_pow E N jQ _ _

end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.card
#print axioms ECPoints.PadicChart.Twist.Higher.perfect
#print axioms ECPoints.PadicChart.Twist.Higher.perfect_flip
#print axioms ECPoints.PadicChart.Twist.Higher.skew
#print axioms ECPoints.PadicChart.Twist.Higher.power_one
