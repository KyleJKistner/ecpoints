import Bridge.PrimeMixed
import Bridge.ProcyclicCounts
import Selmer.ArithInvUnique
import Selmer.TraceGenerator

/-!
# Normalized traces for the rational Galois quotient

For any choice of embeddings and any scalar invariants with reciprocity
and exactness, the fixed-field criterion, dimension bound and H¹ lifting
give a higher trace. Normalizing at a prescribed local cycle makes the
trace unique with that value.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open Arithmetic (Bottom supQ)
open Procyclic Selmer Selmer.Primitive ScalarRealization ArithDual
open Function Filter Topology
attribute [local instance] factInterp

variable {s : Set Nat.Primes} {p : Nat.Primes} {r : ℕ} (hp : p ∈ s)
  (e : Embeddings) (θ : ZMod (p.val ^ r) →+* ZMod p)

variable (M : Marks s)

local notation "A₀" => sites e M
local notation "H₀" => globalConditions hp
local notation "L₀" => localConditions e hp
local notation "W" => powerCharacter hp r
local notation "X" => character hp


theorem site_cont (v : s) :
    ∀ g, Tendsto ((A₀).loc v) (𝓝 g) (𝓝 ((A₀).loc v g)) :=
  fun _ => (continuous_loc e s v.val).continuousAt

include hp in
theorem bound_cd (odd : 2 < p.val) (hs : s.Finite) :
    CD (ZMod p) (𝓝 : GKS (supQ s) → Filter (GKS (supQ s))) :=
  (Defect.scalarCounts_tate (supQ s) (Detection.away hp) odd
    (Detection.support_finite Bottom hs)).cd

def traceLocalization :=
  LinearMap.pi fun v => ScalarRealization.res ((A₀).loc v) (H₀) ((L₀) v) (site_cont e M v)

theorem control (hr : 0 < r) (inj : Injective (traceLocalization hp e M)) :
    ArithInv.Control (A := (A₀)) (O := fun _ => 𝓝) θ (W) (H₀) (L₀) :=
  ⟨reduce_power hp θ hr,power_lc hp r,site_cont e M,inj,lifted_H1 hp e θ hr⟩

variable [Fintype s]

theorem normalized_trace (hr : 0 < r) (odd : 2 < p.val)
    (inj : Injective (traceLocalization hp e M))
    (I : ∀ v, ((L₀) v).H2 →ₗ[ZMod p] ZMod p)
    (hi : ∀ v, Injective (I v))
    (recip : ∀ x : (H₀).H2, ∑ v, I v (traceLocalization hp e M x v) = 0)
    (ex : ScalarRealization.Compact.Exact (A := (A₀)) (H₀) (L₀) (site_cont e M) I)
    (v : s) (z : MixedTrace.cycles ((W).comp ((A₀).loc v)) (𝓝))
    (one : I v (((L₀) v).cls ⟨_,MixedTrace.reduce_cycle (A := (A₀)) (O := fun _ => 𝓝)
      θ (reduce_power hp θ hr) v z⟩) = 1) :
    ∃ T : MixedTrace.Data (A₀) (W) (𝓝) (fun _ => 𝓝),
      T.inv v z = 1 ∧
      (∀ U : MixedTrace.Data (A₀) (W) (𝓝) (fun _ => 𝓝), U.inv v z = 1 → U = T) ∧
      ArithInv.Matches (K := (L₀)) T (reduce_power hp θ hr) I ∧
      ∀ w : s, Bijective (ArithInv.classInv T w) := by
  classical
  have C := control hp e θ M hr inj
  have hn : 0 < p.val ^ r := pow_pos p.property.pos r
  have van (w : s) := scalar_CD ((L₀) w) (Curve.local_cd p w.val)
  have onto (w : s) := invariant_onto hp e w (I w) (hi w)
  obtain ⟨T,_,_,agree⟩ := C.construct_matching (step θ) I recip ex hn v (van v) (onto v)
  obtain ⟨U,hU,matchU⟩ := agree.normalize (step θ) v z one
  refine ⟨U,hU,?_,matchU,fun w => matchU.bijective hn (step θ) w (van w) ⟨hi w,onto w⟩⟩
  have gl := scalar_CD (H₀) (bound_cd hp odd (Set.toFinite s))
  have gen := C.spans_at (step θ) I recip ex gl v z one
  exact fun V hV => gen.data_eq (MixedTrace.zmod hn) V U (hV.trans hU.symm)

omit [Fintype s] in
/-- The choice of normalizing cycle is available at every site. -/
theorem has_normalizer (hr : 0 < r) (v : s)
    (I : ((L₀) v).H2 →ₗ[ZMod p] ZMod p) (hi : Injective I) :
    ∃ z : MixedTrace.cycles ((W).comp ((A₀).loc v)) (𝓝),
      I (((L₀) v).cls ⟨_,MixedTrace.reduce_cycle (A := (A₀)) (O := fun _ => 𝓝)
        θ (reduce_power hp θ hr) v z⟩) = 1 := by
  obtain ⟨z,y,e,hy⟩ := normalizer hp e θ hr v I hi
  refine ⟨z,?_⟩
  exact (congrArg (fun x => I (((L₀) v).cls x)) (Subtype.ext (funext₂ e))).trans hy

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.control
#print axioms ECPoints.Global.Prime.normalized_trace
#print axioms ECPoints.Global.Prime.has_normalizer
