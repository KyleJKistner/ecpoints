import MRField.Release.Bridge.CyclicInvariant
import MRField.Release.Bridge.ProcyclicInflation

/-!
# Local evaluation of absolute scalar classes

The cup representative has norm criterion at every finite place
and invariant given by the valuation at each test place.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open Procyclic LocalCyclic Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization Topology Function

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {p : ℕ} [Fact p.Prime]

theorem absoluteConditions (K : IntermediateField ℚ ℂ) [NumberField K]
    (p : ℕ) [Fact p.Prime] : Conditions (tateLine K p) (𝓝) :=
  ⟨mul_nhds,lc_tateLine K p⟩

variable (y : GK K →* Multiplicative (ZMod p)) (hy : LC₁ (𝓝) y)

def cup (a : Kˣ) : cycles (tateLine K p) (𝓝) := by
  refine ⟨fun g h => Kummer.cocycle p a g * (y h).toAdd,mem_cycles.mpr ⟨?_,?_⟩⟩
  · intro g h
    refine ⟨_,Kummer.lc p a g,_,hy h,fun i hi j hj => ?_⟩
    change Kummer.cocycle p a i = Kummer.cocycle p a g at hi
    change y j = y h at hj
    beta_reduce
    rw [hi,hj]
  · funext g h i
    have he : Kummer.cocycle p a (g*h) = tateLine K p g * Kummer.cocycle p a h +
        Kummer.cocycle p a g := by
      have eq := congrFun (congrFun (Kummer.closed p a) g) h
      rw [s1,Pi.zero_apply,Pi.zero_apply] at eq
      linear_combination -eq
    have hi : (y (h*i)).toAdd = (y h).toAdd + (y i).toAdd :=
      congrArg Multiplicative.toAdd (map_mul y h i)
    simp only [Boundary.d₂,he,hi,Pi.zero_apply]
    ring

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)

omit [NumberField K] in
theorem completionConditions :
    Conditions ((tateLine K p).comp (resK K ι)) (𝓝) :=
  ⟨mul_nhds,fun _ => (continuous_resK K ι).continuousAt (lc_tateLine K p _)⟩

def restrictAt (K : IntermediateField ℚ ℂ) [NumberField K] (p : ℕ) [Fact p.Prime]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) :=
  ScalarRealization.res (resK K ι) (absoluteConditions K p)
    (completionConditions ι) (fun _ => (continuous_resK K ι).continuousAt)

def evaluate (odd : 2 < p) : (absoluteConditions K p).H2 →ₗ[ZMod p] ZMod p :=
  (invariant ι (completionConditions ι) odd).toLinearMap.comp (restrictAt K p ι)

theorem restrict_zero (z : cycles (tateLine K p) (𝓝)) :
    restrictAt K p ι ((absoluteConditions K p).cls z) = 0 ↔ SolvableAt z.val ι :=
  (completionConditions ι).cls_zero
    (pull (resK K ι) (fun _ => (continuous_resK K ι).continuousAt) (tateLine K p) z)

theorem cup_norm (a : Kˣ) :
    restrictAt K p ι ((absoluteConditions K p).cls (cup y hy a)) = 0 ↔
    (Place.fin (finPlace K ι)).algebraUnits a ∈
      (Place.normMap (FinPlace.over (comap_finPlace ι (galCharacter y hy).le_H))).range :=
  (restrict_zero ι _).trans
    (global_norm_iff ι y hy (galCharacter y hy).le_H (fixed_kernel y hy) a)

theorem restrict_cup (a : Kˣ) :
    restrictAt K p ι ((absoluteConditions K p).cls (cup y hy a)) =
      (symbol ι (y.comp (resK K ι)) (local_lc ι y hy) (completionConditions ι)
        ((Place.fin (finPlace K ι)).algebraUnits a)).toAdd := by
  rw [symbol_global]
  rfl

theorem evaluate_cup (odd : 2 < p) (test : y.comp (resK K ι) = localDegreeMod K ι p)
    (a : Kˣ) :
    evaluate ι odd ((absoluteConditions K p).cls (cup y hy a)) =
      ((finPlace K ι).ord ((Place.fin (finPlace K ι)).algebraUnits a) : ZMod p) := by
  rw [evaluate,LinearMap.comp_apply,restrict_cup,degreeSymbol_eq ι _ _ test]
  exact invariant_symbol ι _ odd _

theorem evaluate_pointAt (odd : 2 < p) {S : Set (FinPlace K)} (test : Tests S y)
    (v : S) (a : Kˣ) :
    evaluate (pointAt v.val) odd ((absoluteConditions K p).cls (cup y hy a)) =
      (v.val.ord ((Place.fin v.val).algebraUnits a) : ZMod p) := by
  refine (evaluate_cup y hy (pointAt v.val) odd
    (test _ _ (by simpa only [finPlace_pointAt] using v.property)) a).trans ?_
  exact congrArg (fun t : FinPlace K => (t.ord ((Place.fin t).algebraUnits a) : ZMod p))
    (finPlace_pointAt v.val)

variable {S : Set (FinPlace K)}

def Supported (S : Set (FinPlace K)) (u : (absoluteConditions K p).H2) : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (j : qbar →+* Qpbar q),
    finPlace K j ∉ S → restrictAt K p j u = 0

theorem supported_iff (a : Kˣ) :
    Supported S ((absoluteConditions K p).cls (cup y hy a)) ↔ Off y hy S (Idele.diag a) :=
  ⟨fun h q _ j hj => (cup_norm y hy j a).mp (h q j hj),
   fun h q _ j hj => (cup_norm y hy j a).mpr (h q j hj)⟩

theorem represented (odd : 2 < p) (sur : Surjective y) (test : Tests S y)
    (u : (absoluteConditions K p).H2) (hu : Supported S u) :
    ∃ a : Kˣ, Off y hy S (Idele.diag a) ∧
      u = (absoluteConditions K p).cls (cup y hy a) := by
  obtain ⟨z,rfl⟩ := (absoluteConditions K p).cls_surjective u
  obtain ⟨hz,hd⟩ := mem_cycles.mp z.property
  obtain ⟨a,c,hc,dc⟩ := supported_cup S y odd hy sur
    (fun q _ j hj => (test q j hj).symm ▸ degree_ne j) hz hd
    (fun q _ j hj => (restrict_zero j z).mp (hu q j hj))
  have he : (absoluteConditions K p).cls z = (absoluteConditions K p).cls (cup y hy a) := by
    rw [← sub_eq_zero,← map_sub]
    exact ((absoluteConditions K p).cls_zero _).mpr ⟨c,hc,dc⟩
  exact ⟨a,(supported_iff y hy _).mp (he ▸ hu),he⟩

theorem supported_zero (odd : 2 < p) (u : (absoluteConditions K p).H2) (hu : Supported S u)
    (zero : ∀ v : S, evaluate (pointAt v.val) odd u = 0) : u = 0 := by
  obtain ⟨z,rfl⟩ := (absoluteConditions K p).cls_surjective u
  obtain ⟨hz,hd⟩ := mem_cycles.mp z.property
  apply ((absoluteConditions K p).cls_zero z).mpr
  refine absolute_scalar odd (lc_tateLine K p) hz hd ?_
  intro q _ j
  by_cases hj : finPlace K j ∈ S
  · let v : S := ⟨finPlace K j,hj⟩
    apply solvable_of_pointAt hz hd j
    apply (restrict_zero _ z).mp
    apply (invariant (pointAt v.val) (completionConditions (K := K) _) odd).injective
    rw [map_zero]
    exact zero v
  exact (restrict_zero j z).mp (hu q j hj)

theorem supported_ext (odd : 2 < p) {u w : (absoluteConditions K p).H2}
    (hu : Supported S u) (hw : Supported S w)
    (eq : ∀ v : S, evaluate (pointAt v.val) odd u = evaluate (pointAt v.val) odd w) :
    u = w := by
  apply sub_eq_zero.mp
  apply supported_zero (S := S) odd
  · intro q _ j hj
    rw [map_sub,hu q j hj,hw q j hj,sub_self]
  intro v
  rw [map_sub,eq v,sub_self]

end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.represented
#print axioms ECPoints.Global.Cyclic.supported_ext
