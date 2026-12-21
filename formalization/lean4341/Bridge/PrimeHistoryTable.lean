import Bridge.PrimeHistoryProbe

/-!
# The old corrected cochain over the old support

The correction records only the old primes and the lifted primitive.
The functions are defined before any marked quotient is chosen.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.History
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}

open Selmer.Bar Selmer.Frobenius
open ECPoints.Global.NorthBridge
open ECPoints.Global.Prime.Excision.Marked Marked.FieldModel

variable {R W d : Type*} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  [AddCommGroup W] [Module R W] {f : Translation.Form R W}
  (hp : p ∈ s) (U : Finset s) (c : Cochain f (GKS (supQ s)) d)
  (cyclo : ∀ g, c.χ g = algebraMap (ZMod p) R (character hp g))

local notation "G" => GKS (supQ s)

def coefficient (p : Nat.Primes) (q : s) : Matrix d d R :=
  c.Z (loc point s q.val (probe p q.val))
    (c.primitive (loc point s q.val (North.frob q.val)))

def adjustment (g : G) : Matrix d d R :=
  ∑ q : U, algebraMap (ZMod p) R (κ hp q.val g) • coefficient c p q.val

include cyclo in
theorem adjustment_mul (g h : G) :
    adjustment hp U c (g*h) = adjustment hp U c g + c.χ g • adjustment hp U c h := by
  simp only [adjustment,κ_mul,map_add,map_mul,add_smul,mul_smul,Finset.sum_add_distrib,
    Finset.smul_sum,cyclo]

def corrected : Cochain f (G) d :=
  c.normalize (adjustment hp U c) (adjustment_mul hp U c cyclo)

theorem adjustment_lc : LC₁ (𝓝) (adjustment hp U c) := by
  have lc : LC₁ (𝓝) (fun g q => κ hp (q : U).val g) :=
    fun g => (Filter.eventually_all.mpr (fun q : U => κ_lc hp q.val g)).mono fun _ h => funext h
  intro g
  refine (lc g).mono ?_
  intro h he
  exact Finset.sum_congr rfl fun q _ =>
    congrArg (fun a : ZMod p => algebraMap (ZMod p) R a • coefficient c p q.val)
      (congrFun he q)

theorem corrected_lc (hb : ∀ i j, LC₁ (𝓝) (fun g => c.b g i j)) (i j : d) :
    LC₁ (𝓝) (fun g => (corrected hp U c cyclo).b g i j) := by
  intro g
  refine ((hb i j g).and (adjustment_lc hp U c g)).mono fun h e => ?_
  exact congrArg₂ (· - ·) e.1 (congrArg (fun a : Matrix d d R => a i j) e.2)

theorem adjustment_probe (q : U) (hq : p.val ∣ q.val.val.val - 1) :
    adjustment hp U c (loc point s q.val.val (probe p q.val.val)) =
      coefficient c p q.val := by
  rw [adjustment,Finset.sum_eq_single_of_mem q (Finset.mem_univ q),κ_local,
    (probe_spec hq).2,map_one,one_smul]
  intro v _ hv
  rw [κ_off hp q.val v.val hq (fun h => hv (Subtype.ext h)) _ (probe_spec hq).1,map_zero,zero_smul]

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.corrected
#print axioms ECPoints.Global.Prime.Excision.History.corrected_lc
#print axioms ECPoints.Global.Prime.Excision.History.adjustment_probe
