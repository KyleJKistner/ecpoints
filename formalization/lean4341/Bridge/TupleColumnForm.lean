import Bridge.TupleCoherent

/-!
# The Weil law on the two columns

The full character-valued pairing is alternating on all images of the
column map. A primitive Weil basis at level p^(m+1) produces a character
nontrivial on the last cyclotomic layer at level π^(m+1).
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
local notation "b" => unscaled E p q m
variable {O : Type} [CommRing O] [StarRing O]
  (C : Cyclo.Data O (ZMod p.val) p.val)
local notation "S" => Cyclo.Data.R C m
local notation "σ" => Coeff.action C m A
local notation "Dμ" => S →+ Additive Kˣ

local notation "P" => characterPair E p q m C
local notation "T" => tor A (p.val^m)

omit [E.IsElliptic] in
lemma column_entries (x : T) (i : I) :
    (column x).val.val i ∈ AddSubgroup.zmultiples x.val := by
  let D := AddSubgroup.zmultiples x.val
  have h (n : ℕ) (j : I) : ((factor p.val A ^ n) (spikeMap p.val A x.val)).val j ∈ D := by
    induction n generalizing j with
    | zero =>
      rw [pow_zero]
      change (spikeMap p.val A x.val).val j ∈ D
      rw [spike_apply]
      apply D.sub_mem
      · split
        · exact AddSubgroup.mem_zmultiples _
        · exact D.zero_mem
      · split
        · exact AddSubgroup.mem_zmultiples _
        · exact D.zero_mem
    | succ n ih =>
      rw [pow_succ',mul_apply,ext_factor]
      exact D.sum_mem fun k _ => D.nsmul_mem (ih (j+k)) k.val
  exact h m i

omit [E.IsElliptic] in
lemma scalar_entries (D : AddSubgroup A) (s : S) (y : L) (hy : ∀ i, y.val.val i ∈ D) :
    ∀ i, (σ s y).val.val i ∈ D := by
  revert y
  refine Coeff.induction C m
    (fun a => ∀ y : L, (∀ i, y.val.val i ∈ D) → ∀ i, (σ a y).val.val i ∈ D)
    ?_ ?_ ?_ ?_ ?_ ?_ s
  · intro y hy i
    rw [Coeff.root_action]
    exact hy (i+1)
  · intro y _ i
    rw [map_zero]
    exact D.zero_mem
  · intro y hy i
    rw [map_one]
    exact hy i
  · intro a c ha hc y hy i
    rw [map_add]
    exact D.add_mem (ha y hy i) (hc y hy i)
  · intro a ha y hy i
    rw [map_neg]
    exact D.neg_mem (ha y hy i)
  · intro a c ha hc y hy i
    rw [map_mul,mul_apply]
    exact ha _ (hc y hy) i

theorem column_self (x : T) : P (column x) (column x) = 0 := by
  have h0 : symbol E (p.val^m) jQ x x = 0 :=
    congrArg Additive.ofMul ((weil_law _).self (toTorsion E _ _ x))
  apply AddMonoidHom.ext
  intro s
  rw [evaluate,scalar_balance,column_pair]
  have h := scalar_entries E p q m C _ (star s) (column x) (column_entries E p q m x) (-1)
  obtain ⟨a,ha⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have hread : readAt (-1) (σ (star s) (column x)) = a • x := Subtype.ext ha.symm
  rw [hread,map_zsmul,h0,smul_zero]
  rfl

set_option maxHeartbeats 250000 in
theorem column_swap (x y : T) : P (column y) (column x) = -P (column x) (column y) := by
  have h := column_self E p q m C (x+y)
  rw [map_add,left_add,right_add,right_add,column_self,column_self] at h
  have aux {V : Type} [AddCommGroup V] {a c : V} (e : 0+a+(c+0) = 0) : c = -a := by
    rw [zero_add,add_zero] at e
    exact eq_neg_of_add_eq_zero_right e
  exact aux (V := Dμ) (a := P (column x) (column y)) (c := P (column y) (column x)) h

local notation "T₁" => tor A (p.val^(m+1))
local notation "S₁" => C.R (m+1)
local notation "σ₁" => Coeff.action C (m+1) A
local notation "P₁" => characterPair E p q (m+1) C

lemma last_column (x : T₁) (i : I) :
    (σ₁ (C.fJ (m+1) C.π ^ m) (column x)).val.val i = (p.val^m : ℕ) • x.val := by
  have hx : p.val • (p.val^m : ℕ) • x.val = 0 := by
    rw [← mul_nsmul,← pow_succ]
    exact killed x
  have he : (TupleLevel.pi p.val A ^ m) (column x).val =
      factor p.val A (spikeMap p.val A ((p.val^m : ℕ) • x.val)) := by
    rw [column_val,pow_succ,mul_apply,← mul_apply,cancel_power,
      AddMonoid.End.natCast_apply,← map_nsmul,← map_nsmul]
  let := tupleModule C p.property A
  let u := tupleModel C p.property A
  have onto' : Function.Surjective (TupleLevel.pi p.val A) := onto E p q C p.property
  have hemb (z : A) : u.embed z = spikeMap p.val A z := Subtype.ext (u.coord_embed _)
  rw [Coeff.uniform_pow,he,factor_scalar C p.property onto',← hemb]
  change u.coord (Augment.factor C • u.embed ((p.val^m : ℕ) • x.val)) i = _
  rw [u.factor_apply]
  have h0 : p.val • Augment.spike ((p.val^m : ℕ) • x.val) i = 0 := by
    unfold Augment.spike
    split
    · exact hx
    · exact smul_zero _
  rw [h0,sub_zero]

lemma socle_value (x y : T₁) :
    P₁ (column x) (column y) (star (C.fJ (m+1) C.π ^ m)) =
      (p.val^m : ℕ) • symbol E (p.val^(m+1)) jQ x y := by
  rw [evaluate,scalar_balance,star_star,column_pair]
  have h : readAt (-1) (σ₁ (C.fJ (m+1) C.π ^ m) (column y)) =
      (p.val^m : ℕ) • y := Subtype.ext (last_column E p q m C y (-1))
  rw [h,map_nsmul]

theorem socle_nonzero (x y : T₁)
    (hxy : IsPrimitiveRoot (symbol E (p.val^(m+1)) jQ x y).toMul (p.val^(m+1))) :
    P₁ (column x) (column y) (star (C.fJ (m+1) C.π ^ m)) ≠ 0 := by
  rw [socle_value]
  intro h
  have hd : p.val^(m+1) ∣ p.val^m := hxy.dvd_of_pow_eq_one _ (congrArg Additive.toMul h)
  exact Nat.not_lt_of_le (Nat.le_of_dvd (pow_pos p.property.pos m) hd)
    (pow_lt_pow_right₀ p.property.one_lt (Nat.lt_succ_self _))

theorem primitive_pair :
    ∃ x y : T, IsPrimitiveRoot (symbol E (p.val^m) jQ x y).toMul (p.val^m) := by
  let Z := Theta.base E jQ
  obtain ⟨f⟩ := Z.torsion_basis (n := p.val^m) (Nat.cast_ne_zero.mpr (NeZero.ne _))
  obtain ⟨x,hx⟩ := (toTorsion_bijective E _ jQ).2 (f 0)
  obtain ⟨y,hy⟩ := (toTorsion_bijective E _ jQ).2 (f 1)
  refine ⟨x,y,?_⟩
  change IsPrimitiveRoot (EC.wei (toTorsion E _ jQ x) (toTorsion E _ jQ y)) _
  rw [hx,hy]
  exact (weil_law _).primitive f

end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.column_swap
#print axioms ECPoints.PadicChart.Twist.Higher.socle_nonzero
#print axioms ECPoints.PadicChart.Twist.Higher.primitive_pair
