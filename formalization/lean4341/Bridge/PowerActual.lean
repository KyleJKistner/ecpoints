import Bridge.PowerGeom
import Bridge.PowerSite
import Bridge.ProcyclicAction

/-!
# The geometric chart at every rational prime

The global module is the relative trace kernel on unramified geometric
points. The local module is the literal full point group of primitive
tuples, twisted by the restricted character. No assumption on that
restriction enters the chart.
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

local notation "D" => data E p a hp good K χ lc
local notation "A" => matrix E p a hp good K χ
local notation "d" => multiplier E p a hp good K
local notation "u" => frame E p a hp good K χ lc
local notation "act₀" => act E p a hp good K χ lc


include lc in
theorem reduce_lc (m : ℕ) : LC₁ (𝓝) (reduce (A) ((C).fJ m)) := by
  let := M
  exact Signed.tower_reduce_lc ((D).frameAt (u) (A) (act₀)) m ((C).fJ m) ((C).ker m)

include lc in
theorem residual_lc : LC₁ (𝓝) (Frame.action (A) (C).ρ) := by
  let := M
  exact Signed.reduced_action_lc (C).ρ
    (Signed.tower_reduce_lc ((D).frameAt (u) (A) (act₀)) 1 (C).ρ
      (fun x => by rw [pow_one]; exact (C).kernel x))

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

local notation "ξ" => localChar p a χ q
local notation "U" => RelativeTwist.action (B) (Curve.localAction E q) (ξ)
local notation "M₁" => localModule E p a K q

def chart :
    letI := M
    PowerLocal.Chart (C) p.val a (twist E p a hp good K χ) (j) (𝓝)
      (if q.val = p.val then 1 else 0) := by
  letI := M
  letI := M₁
  have ht := localChar_lc p a χ lc q
  refine {
    «B» := V
    group := inferInstance
    module := M₁
    «U» := U
    commute := ?_
    orbit := PowerLocal.orbit E p q a (ξ) ht
    compact := Twist.compact _
    divisible := PowerLocal.divisible E p q a
    i := localLinear E p a hp good K q
    inj := localization_injective E p a q s
    equiv := localization_act E p a hp good K χ q
    first := full_first E p a hp good K q
    lattice := PowerLocal.lattice E p q a (ξ) ht }
  intro g x
  rw [local_root E p a K q,local_root E p a K q]
  exact RelativeTwist.commute (B) (Curve.localAction E q) (ξ) 1 g x

local notation "X" => chart E p a hp good K χ lc q


abbrev diagonal : (Two → ZMod p) →+ (V) := AddMonoidHom.mk'
  (fun x => ⟨fun _ => Curve.localEmbed E p q x,fun i => by
    change ∑ _ : B, Curve.localEmbed E p q x = 0
    rw [Finset.sum_const,Finset.card_univ,RelativeTwist.card_kernel,Curve.embed_killed]⟩)
  (fun x y => Subtype.ext (funext fun _ => map_add _ x y))

abbrev phi : AddMonoid.End (V) := translate (B) 1 - 1

theorem chart_first (x : Two → K.A) :
    letI := M
    (X).i ((D).tower.t 1 ((u) x)) = diagonal E p a q ((C).ρ ∘ x) := by
  let := M
  apply Subtype.ext
  funext i
  change Signed.localPoint E q s (((D).tower.t 1 ((u) x)).val i) = _
  rw [first_value E p a hp good K χ lc]
  rfl

theorem chart_phi (x : V) :
    letI := M
    ((X).place (D) (u) (A) (act₀)).φ x = phi E p a q x := by
  let := M
  let := M₁
  change (C).uniformInOrder • x = _
  rw [Cyclo.Data.uniformInOrder,sub_smul,one_smul,local_root E p a K q]
  rfl

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.chart
#print axioms ECPoints.Global.NorthBridge.Higher.chart_first
#print axioms ECPoints.Global.NorthBridge.Higher.chart_phi
