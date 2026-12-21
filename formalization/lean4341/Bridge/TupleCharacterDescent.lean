import Bridge.TupleColumnWeil

/-!
# Simultaneous coboundaries for a finite character module

An identity after each scalar evaluation does not by itself give
compatible primitives. Decompose the finite indexing group into cyclic
summands. On each generator, Hilbert 90 provides a primitive killed by
the precise order of the summand. These values extend to a continuous
cochain in the full character group.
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
open scoped DirectSum

namespace Characters

section Basis
variable {A C ι : Type*} [AddCommGroup A] [AddCommGroup C] [DecidableEq ι]
  {n : ι → ℕ} (e : A ≃+ ⨁ i, ZMod (n i))

def axis (i : ι) : A :=
  e.symm (DirectSum.of (fun j => ZMod (n j)) i 1)

lemma axis_order (i : ι) : n i • axis e i = 0 := by
  unfold axis
  rw [← map_nsmul,← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod (n i)),ZMod.natCast_self,
    zero_smul,map_zero,map_zero]

lemma ext_axes (f g : A →+ C) (h : ∀ i, f (axis e i) = g (axis e i)) : f = g := by
  have h' : f.comp e.symm.toAddMonoidHom = g.comp e.symm.toAddMonoidHom := by
    apply DirectSum.addHom_ext
    intro i x
    obtain ⟨a,ha⟩ := ZMod.intCast_surjective x
    have he : x = a • (1 : ZMod (n i)) := by rw [← Int.cast_smul_eq_zsmul (ZMod (n i)),
      smul_eq_mul,mul_one,ha]
    rw [he,map_zsmul,map_zsmul,map_zsmul]
    exact congrArg (a • ·) (h i)
  apply AddMonoidHom.ext
  intro x
  have ht := DFunLike.congr_fun h' (e x)
  simpa only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply] using ht

def cyclic {n : ℕ} (x : C) (h : n • x = 0) : ZMod n →+ C :=
  ZMod.lift n ⟨zmultiplesHom C x,by
    change (n : ℤ) • x = 0
    rw [natCast_zsmul,h]⟩

lemma cyclic_one {n : ℕ} (x : C) (h : n • x = 0) : cyclic x h 1 = x := by
  unfold cyclic
  rw [← Int.cast_one,ZMod.lift_coe]
  exact one_zsmul x

def extend (x : ι → C) (h : ∀ i, n i • x i = 0) : A →+ C :=
  (DirectSum.toAddMonoid (fun i => cyclic (x i) (h i))).comp e.toAddMonoidHom

lemma extend_axis (x : ι → C) (h : ∀ i, n i • x i = 0) (i : ι) :
    extend e x h (axis e i) = x i := by
  simp only [extend,axis,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply,DirectSum.toAddMonoid_of,cyclic_one]
end Basis

variable (p q : Nat.Primes)
local notation "G" => GLoc q
local notation "K" => Arith.Local.Qpbar q
local notation "C" => Additive Kˣ

def action (g : G) : C →+ C :=
  AddMonoidHom.mk' (fun x => Additive.ofMul ((atPrime p q).act g x.toMul))
    (fun x y => congrArg Additive.ofMul (map_mul ((atPrime p q).act g) x.toMul y.toMul))

variable {A : Type*} [AddCommGroup A]

def d1 (c : G → A →+ C) (g h : G) : A →+ C :=
  c g + (action p q g).comp (c h) - c (g*h)

lemma d1_apply (c : G → A →+ C) (g h : G) (a : A) :
    (d1 p q c g h a).toMul =
      (c g a).toMul * (atPrime p q).act g (c h a).toMul / (c (g*h) a).toMul := rfl


theorem coherent [Finite A] (f : G → G → A →+ C)
    (hf : ∀ a, Coboundary p q (fun g h => (f g h a).toMul)) :
    ∃ c : G → A →+ C, IsLocallyConstant c ∧ d1 p q c = f := by
  classical
  obtain ⟨ι,fin,n,hn,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  have h0 (i : ι) (g h : G) : (f g h (axis e i)).toMul ^ n i = 1 := by
    change (n i • f g h (axis e i)).toMul = 1
    rw [← map_nsmul,axis_order,map_zero]
    rfl
  choose v hv hpow hit using fun i =>
    descend p q (Nat.ne_of_gt ((Nat.zero_lt_one).trans (hn i))) (hf (axis e i)) (h0 i)
  let c (g : G) : A →+ C :=
    extend e (fun i => Additive.ofMul (v i g)) (fun i => congrArg Additive.ofMul (hpow i g))
  have cv (g : G) (i : ι) : (c g (axis e i)).toMul = v i g :=
    congrArg Additive.toMul (extend_axis e _ _ i)
  refine ⟨c,?_,?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have hc : ∀ᶠ h in 𝓝 g, ∀ i, v i h = v i g :=
      eventually_all.mpr fun i => (hv i).eventually_eq g
    filter_upwards [hc] with h hh
    apply ext_axes e
    intro i
    apply Additive.toMul.injective
    rw [cv,cv,hh]
  · funext g h
    apply ext_axes e
    intro i
    apply Additive.toMul.injective
    rw [d1_apply,cv,cv,cv]
    exact hit i g h

theorem coherent_iff [Finite A] (f : G → G → A →+ C) :
    (∃ c : G → A →+ C, IsLocallyConstant c ∧ d1 p q c = f) ↔
      ∀ a, Coboundary p q (fun g h => (f g h a).toMul) := by
  refine ⟨?_,coherent p q f⟩
  rintro ⟨c,hc,rfl⟩ a
  exact ⟨fun g => (c g a).toMul,hc.comp (fun x => (x a).toMul),fun _ _ => rfl⟩

end Characters
end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.Characters.coherent_iff
