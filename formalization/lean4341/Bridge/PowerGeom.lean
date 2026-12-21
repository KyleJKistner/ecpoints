import Bridge.PowerPoints
import Bridge.PowerColumns
import Bridge.ProcyclicChart

/-!
# Localizations of the signed primitive tuple action

The local point group consists of tuples summing to zero on each
coset. At the first cyclotomic level all entries coincide and are
killed by p. The embedding fills this entire kernel.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 175000
namespace ECPoints.Global.NorthBridge.Higher

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame
open Selmer.SwitchRing.Frame.Arithmetic (TateData baseline)
open Function Topology ECPoints.PrimePowerSwitch

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℕ) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  (K : Coef.Model p.val (p.val ^ (a+1)))
  (χ : Additive (GKS (supQ s)) →+ Fin (p.val ^ (a+1)))
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "R" => GKS (supQ s)
local notation "nS" => p.val^(a+1)
local notation "N₀" => (rfl : p.val^(a+1) = p.val^(a+1))
local notation "C" => K.C
local notation "T" => Core p.val (p.val^a) (nS) (P)
local notation "M" => tupleOrder (C) (D₀) (N₀) K.primitive (P)
local notation "rot" => tupleOrder_spec (C) (D₀) (N₀) K.primitive
local notation "plain₀" => plain (C) (D₀) (N₀) K.primitive K.complete (rot)
local notation "f" => coefficient (D₀) (C) K.complete
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open ECPoints.RelativeTwist (kernel Tuples translate toTuple primitiveEquiv)
open ECPoints.PadicChart
open scoped Fin.CommRing Classical ECPoints.Tate

variable (q : Nat.Primes)
local notation "j" => Prime.loc point s q
local notation "B" => kernel (pow_succ p.val a)
local notation "L" => Curve.localGeom E q
local notation "V" => Tuples (B) (L)
local notation "Φ" => primitiveEquiv (pow_succ p.val a) (L)
local notation "I" => Iff.mpr (Nat.irreducible_iff_nat_prime p.val) p.property


abbrev localChar : Additive (North.GLoc q) →+ Fin (nS) :=
  χ.comp (MonoidHom.toAdditive (j))

local notation "ξ" => localChar p a χ q
local notation "U" => RelativeTwist.action (B) (Curve.localAction E q) (ξ)

include lc in
theorem localChar_lc : LC₁ (𝓝) (fun g => (ξ) (.ofMul g)) :=
  fun g => (Prime.continuous_loc point s q).continuousAt.eventually (lc ((j) g))

abbrev localization (s : Set Nat.Primes) :
    Core p.val (p.val^a) (nS) (unramifiedPoints E s) →+ (V) :=
  (toTuple (B) (Signed.localPoint E q s)).comp
    (primitiveEquiv (pow_succ p.val a) (unramifiedPoints E s)).toAddMonoidHom

omit [E.IsElliptic] in
theorem localization_injective (s : Set Nat.Primes) : Injective (localization E p a q s) :=
  (RelativeTwist.toTuple_injective (B)
    (show Injective (Signed.localPoint E q s) from (Pt.act_injective (A := E) (North.via q)).comp Subtype.val_injective)).comp
      (primitiveEquiv (pow_succ p.val a) (unramifiedPoints E s)).injective

theorem localization_act (g : North.GLoc q) (x : T) :
    localization E p a q s (twist E p a hp good K χ ((j) g) x) =
      (U) g (localization E p a q s x) := by
  apply Subtype.ext
  funext i
  rw [RelativeTwist.action_apply]
  change Signed.localPoint E q s ((twist E p a hp good K χ ((j) g) x).val i) = _
  rw [twist_apply,Signed.localPoint_act]
  rfl


local notation "S" => spin p.val (p.val^a) (nS) (L)
local notation "rel₀" => spin_rel (N := p.val^(a+1)) (E := Curve.localGeom E q) p.val (p.val^a)

@[instance_reducible] def localModule : Module (C).order (V) :=
  letI := orderModule (C) (I) (N₀) K.primitive (S) (rel₀)
  (Φ).symm.module (C).order

omit [E.IsElliptic] in
theorem local_root (y : V) :
    letI := localModule E p a K q
    (C).rootInOrder • y = translate (B) 1 y := by
  let := orderModule (C) (I) (N₀) K.primitive (S) (rel₀)
  let := localModule E p a K q
  change (Φ) ((C).rootInOrder • (Φ).symm y) = _
  rw [order_root (C) (I) (N₀) K.primitive (S) (rel₀), RelativeTwist.primitive_spin,
    AddEquiv.apply_symm_apply]

local notation "M₁" => localModule E p a K q

def localLinear :
    letI := M
    letI := M₁
    (T) →ₗ[(C).order] (V) := by
  letI := M
  letI := M₁
  refine Twist.linear (C) (localization E p a q s) ?_
  intro x
  rw [local_root E p a K q,tupleOrder_spec]
  rfl


include hp good in
theorem full_first (y : V) :
    letI := M₁
    (C).uniformInOrder • y = 0 → ∃ x, localization E p a q s x = y := by
  let := M₁
  intro hy
  rw [Cyclo.Data.uniformInOrder,sub_smul,one_smul,local_root,sub_eq_zero] at hy
  have hz : ((S) - 1) ((Φ).symm y) = 0 := by
    change (S) ((Φ).symm y) - (Φ).symm y = 0
    apply sub_eq_zero.mpr
    apply (Φ).injective
    rw [RelativeTwist.primitive_spin,AddEquiv.apply_symm_apply,hy]
  obtain ⟨z,hz'⟩ := PrimePowerSwitch.diagonal.surjective
    (⟨_,hz⟩ : ((S) - 1).ker)
  obtain ⟨v,hv⟩ := Curve.embed_full E p q z.val (AddMonoidHom.mem_ker.mp z.property)
  refine ⟨(PrimePowerSwitch.diagonal ((D₀).first v)).val,?_⟩
  apply Subtype.ext
  funext i
  change Curve.localEmbed E p q v = y.val i
  exact hv.trans (congrArg
    (fun z : ((S)-1).ker => ((Φ) z.val).val i) hz' |>.trans
      (congrArg (fun y : V => y.val i) ((Φ).apply_symm_apply y)))

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.localization_act
#print axioms ECPoints.Global.NorthBridge.Higher.local_root
#print axioms ECPoints.Global.NorthBridge.Higher.localLinear
#print axioms ECPoints.Global.NorthBridge.Higher.full_first
