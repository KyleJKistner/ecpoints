import Selmer.SpanEndpoint
import Bridge.PrimeSupport

/-!
# The unramified local groups for silent-place excision

Arithmetic Frobenius maps to one in the profinite integers. The
residue maps and neighbourhood basis supply the procyclic witness
used for the scalar compact trace.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

abbrev Unram := Multiplicative ZHat

def arith : Unram := Multiplicative.ofAdd 1

def residue (n : ℕ) (x : Unram) : ℕ :=
  if h : 0 < n then
    letI : NeZero n := ⟨h.ne'⟩
    (ZHat.mod n x.toAdd).val
  else 0

lemma residue_eq (n : ℕ) [NeZero n] (x : Unram) :
    residue n x = (ZHat.mod n x.toAdd).val := by
  rw [residue,dite_eq_left (NeZero.pos n)]

def procyclic : Selmer.ExcisionTrace.Procyclic (𝓝 : Unram → Filter Unram) where
  fr := arith
  residue := residue
  bounded n hn x := by
    let : NeZero n := ⟨hn.ne'⟩
    rw [residue_eq]
    exact ZMod.val_lt _
  lc n hn x := by
    let : NeZero n := ⟨hn.ne'⟩
    have h := (ZHat.continuous_mod n).comp (continuous_toAdd (X := ZHat))
    filter_upwards [h.continuousAt (isOpen_discrete {ZHat.mod n x.toAdd} |>.mem_nhds rfl)]
      with y hy
    rw [residue_eq,residue_eq]
    exact congrArg ZMod.val hy
  power n hn j := by
    let : NeZero n := ⟨hn.ne'⟩
    rw [residue_eq,arith,← ofAdd_nsmul,nsmul_eq_mul,mul_one]
    change (ZHat.mod n (j : ZHat)).val = _
    rw [map_natCast,ZMod.val_natCast]
  basis x U h := by
    obtain ⟨n,_,sub⟩ := (ZHat.hasBasis_mod x.toAdd).mem_iff.mp
      (continuous_ofAdd.continuousAt.preimage_mem_nhds h)
    refine ⟨n,n.property,fun y hy => sub ?_⟩
    rw [residue_eq,residue_eq] at hy
    exact ZMod.val_injective _ hy
  compact U h := by
    obtain ⟨F,_,cover⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => h x)
    refine ⟨F,fun x => ?_⟩
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (cover (Set.mem_univ x))
    obtain ⟨h,a⟩ := Set.mem_iUnion.mp ha
    exact ⟨_,h,a⟩

variable (e : Embeddings) {s : Set Nat.Primes} (q : Nat.Primes)

def lift : Unram →* GQp q where
  toFun x := ZHat.pow (North.frob q) x.toAdd
  map_one' := ZHat.pow_zero _
  map_mul' _ _ := ZHat.pow_add _ _ _

lemma continuous_lift : Continuous (lift q) :=
  ZHat.continuous_pow.comp (continuous_const.prodMk continuous_toAdd)

lemma lift_arith : lift q arith = North.frob q := by
  change ZHat.pow (North.frob q) 1 = North.frob q
  simpa only [Nat.cast_one,pow_one] using ZHat.pow_natCast (North.frob q) 1

lemma lift_degree (x : Unram) : (Curve.northDegree q).d (lift q x) = x :=
  (Curve.northDegree q).section_apply x.toAdd

def unramLoc (s : Set Nat.Primes) : Unram →* GKS (supQ s) :=
  (loc e s q).comp (lift q)

lemma continuous_unramLoc : Continuous (unramLoc e q s) :=
  (continuous_loc e s q).comp (continuous_lift q)

lemma factor (h : q ∉ s) (g : GQp q) :
    unramLoc e q s ((Curve.northDegree q).d g) = loc e s q g := by
  let x := (Curve.northDegree q).d g
  have inert : g⁻¹ * lift q x ∈ North.inertia q := by
    apply (Curve.northDegree q).trivial.mp
    let D := (Curve.northDegree q).d
    exact (map_mul D _ _).trans ((congrArg₂ (· * ·) (map_inv D g)
      (lift_degree q x)).trans (inv_mul_cancel x))
  have zero : loc e s q (g⁻¹ * lift q x) = 1 := by
    rw [Curve.local_inertia_eq] at inert
    exact Detection.pi_inertia (e q) (fun hv => h
      ((Detection.support_finPlace Bottom _).mp hv)) inert
  rw [map_mul,map_inv,inv_mul_eq_one] at zero
  exact zero.symm

end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.procyclic
#print axioms ECPoints.Global.Prime.Excision.factor
