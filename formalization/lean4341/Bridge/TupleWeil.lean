import Bridge.TupleTorsion
import Bridge.TupleTheta

/-!
# Affine Weil pairings over an algebraically closed field of characteristic zero

Use the projective Weil law at every positive level. Nondegeneracy
follows from primitivity on a basis over ℤ/n, including composite n.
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

section Abstract
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} [NeZero n]

omit [IsAlgClosed K] in
lemma weil_law (E : EC K) : EC.WeilLaw E n :=
  let _ : EC.WeilTheory := EC.WeilTheory.assemblyStep
  EC.WeilTheory.law _ (Nat.cast_ne_zero.mpr (NeZero.ne _))

lemma weil_separates (E : EC K) (Q : E.torsion n) (h : ∀ P, EC.wei P Q = 1) : Q = 0 := by
  let w : EC.WeilLaw E n := weil_law E
  obtain ⟨b⟩ := E.torsion_basis (n := n) (Nat.cast_ne_zero.mpr (NeZero.ne _))
  have hroot : IsPrimitiveRoot (EC.wei (b 0) (b 1)) n := w.primitive b
  let a := b.repr Q 0
  let d := b.repr Q 1
  have hb : a • b 0 + d • b 1 = Q := by
    simpa only [Fin.sum_univ_two] using b.sum_repr Q
  have hc (r s : ZMod n) : r*d - a*s = 0 := by
    have he := w.det_pow (b 0) (b 1) r a s d
    rw [hb,h] at he
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr
      (hroot.dvd_of_pow_eq_one _ he.symm)
    rwa [ZMod.natCast_zmod_val] at hz
  have hd : d = 0 := by simpa using hc 1 0
  have ha : a = 0 := by simpa using hc 0 1
  rw [← hb,ha,hd,zero_smul,zero_smul,zero_add]

end Abstract

section Affine
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
  (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (i : ℚ →+* K)
local notation "U" => tor (Pt (E.map i)) n

def toTorsion : U →+ (Theta.base E i).torsion n :=
  AddMonoidHom.mk' (fun x => Theta.torsion E n i x.val (killed x))
    (fun x y => Subtype.ext (map_add (Theta.project E i) x.val y.val))

omit [CharZero K] [IsAlgClosed K] in
lemma toTorsion_bijective : Function.Bijective (toTorsion E n i) := by
  let f := Theta.project E i
  constructor
  · exact fun x y h => Subtype.ext (f.injective (congrArg Subtype.val h))
  · intro P
    have h : n • f.symm P.val = 0 := by
      rw [← map_nsmul,show n • P.val = 0 from P.property,map_zero]
    let X : U := ⟨f.symm P.val, AddMonoidHom.mem_ker.mpr (by
      erw [AddMonoid.End.natCast_apply]; exact h)⟩
    exact ⟨X, Subtype.ext (f.apply_symm_apply P.val)⟩

variable [NeZero n]

def symbol : U →+ U →+ Additive Kˣ :=
  let w : EC.WeilLaw (Theta.base E i) n := weil_law _
  let f := toTorsion E n i
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => Additive.ofMul (EC.wei (f x) (f y)))
    (fun y z => by rw [map_add,w.add_right]; rfl))
    (fun x y => AddMonoidHom.ext fun z => by
      change Additive.ofMul (EC.wei (f (x+y)) (f z)) =
        Additive.ofMul (EC.wei (f x) (f z)) + Additive.ofMul (EC.wei (f y) (f z))
      rw [map_add,w.add_left]; rfl)

omit [IsAlgClosed K] in
lemma symbol_swap (x y : U) : symbol E n i x y = -symbol E n i y x :=
  congrArg Additive.ofMul ((weil_law _).alt (toTorsion E n i x) (toTorsion E n i y))

omit [IsAlgClosed K] in
lemma symbol_pow (x y : U) : (symbol E n i x y).toMul ^ n = 1 :=
  (weil_law _).pow (toTorsion E n i x) (toTorsion E n i y)

lemma symbol_detect (y : U) (h : ∀ x, symbol E n i x y = 0) : y = 0 := by
  apply (toTorsion_bijective E n i).1
  rw [map_zero]
  apply weil_separates
  intro P
  obtain ⟨x,rfl⟩ := (toTorsion_bijective E n i).2 P
  exact congrArg Additive.toMul (h x)

lemma tor_card : Nat.card U = n^2 :=
  (Nat.card_congr (Equiv.ofBijective _ (toTorsion_bijective E n i))).trans
    (EC.card_torsion _ (Nat.cast_ne_zero.mpr (NeZero.ne _)))

lemma tor_finite : Finite U :=
  Nat.finite_of_card_ne_zero ((tor_card E n i).symm ▸ pow_ne_zero 2 (NeZero.ne n))


variable {K' : Type} [Field K'] [IsAlgClosed K'] [CharZero K']

omit [IsAlgClosed K] [IsAlgClosed K'] in
lemma symbol_map (f : K →+* K') (j : ℚ →+* K') (h : f.comp i = j)
    (x y : U) (u v : tor (Pt (E.map j)) n)
    (hx : u.val = Pt.map f (congrArg E.map h) x.val)
    (hy : v.val = Pt.map f (congrArg E.map h) y.val) :
    (symbol E n j u v).toMul = Units.map f (symbol E n i x y).toMul := by
  subst j
  change (Theta.base E (f.comp i)).weil n (Theta.project E _ u.val) (Theta.project E _ v.val) = _
  rw [hx,hy]
  erw [Theta.project_map E i f x.val,Theta.project_map E i f y.val]
  exact (weil_law _).map (toTorsion E n i x) (toTorsion E n i y) f

end Affine

instance period_ne_zero (p m : ℕ) [NeZero p] : NeZero (period p m) :=
  ⟨pow_ne_zero _ (NeZero.ne p)⟩

end TupleLevel
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.TupleLevel.symbol_detect
#print axioms ECPoints.PadicChart.TupleLevel.symbol_map
#print axioms ECPoints.PadicChart.TupleLevel.tor_card
