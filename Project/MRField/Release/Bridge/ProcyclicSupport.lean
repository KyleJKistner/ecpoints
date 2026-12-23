import MRField.Release.Bridge.ProcyclicArchive
import MRField.Release.Bridge.ProcyclicFactor
import OAI.NumberTheory.Transcendence.Arith.MaxUnramified

/-!
# Actual finite-place restrictions and support

The degree maps, inertia groups, local embeddings, and maximal quotient
unramified outside S are OAI's. Every continuous two-cocycle with finite
coefficients admits unramified local primitives away from finitely many
rational primes, uniformly over the embeddings at each remaining prime.
An S-ramified cocycle has such primitives at every omitted place.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Function Filter Selmer Selmer.Bar Selmer.Primitive
open ECPoints.Local.Unramified
open scoped Topology

variable {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
  {K : IntermediateField ℚ ℂ} [NumberField K] {q : ℕ} [Fact q.Prime]

section Local

variable [Finite V]

theorem Cycle.absolute {L : GQp q →* Module.End k V} {z : GQp q → GQp q → V}
    (C : Cycle L z) (hz : Factors₂ (absDegree q) z) :
    ∃ b : GQp q → V, LC₁ (𝓝) b ∧ d1 L b = z ∧
      (∀ i ∈ inertia q, b i = z 1 1) ∧ (∀ g i, i ∈ inertia q → b (g*i) = b g) := by
  obtain ⟨F,hF⟩ := absDegree_surjective q (Multiplicative.ofAdd 1)
  let D : Degree (inertia q) F := ⟨absDegree q,continuous_absDegree q,ker_absDegree q,hF⟩
  obtain ⟨b,hb,db,_,h⟩ := C.unramified D hz
  exact ⟨b,hb,db,h⟩

theorem Cycle.numberField {ι : qbar →+* Qpbar q}
    {L : localGal K ι →* Module.End k V} {z : localGal K ι → localGal K ι → V}
    (C : Cycle L z) (hz : Factors₂ (localDegree K ι) z) :
    ∃ b : localGal K ι → V, LC₁ (𝓝) b ∧ d1 L b = z ∧
      (∀ i : localGal K ι, (i : GQp q) ∈ inertia q → b i = z 1 1) ∧
      (∀ g i : localGal K ι, (i : GQp q) ∈ inertia q → b (g*i) = b g) := by
  obtain ⟨F,hF⟩ := localDegree_surjective K ι (Multiplicative.ofAdd 1)
  let D : Degree ((inertia q).subgroupOf (localGal K ι)) F :=
    ⟨localDegree K ι,continuous_localDegree K ι,ker_localDegree K ι,hF⟩
  obtain ⟨b,hb,db,_,h⟩ := C.unramified D hz
  exact ⟨b,hb,db,h⟩

end Local

section Quotient

variable (S : Set (FinPlace K)) (ι : qbar →+* Qpbar q)

/-- Localization on the maximal extension unramified outside S. -/
def quotientLoc : localGal K ι →* GKS S :=
  (QuotientGroup.mk' (ramKernel S)).comp (resK K ι)

theorem continuous_quotientLoc : Continuous (quotientLoc S ι) :=
  QuotientGroup.continuous_mk.comp (continuous_resK K ι)

theorem inertia_quotientLoc (hv : finPlace K ι ∉ S)
    (i : localGal K ι) (hi : (i : GQp q) ∈ inertia q) : quotientLoc S ι i = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (inertiaAt_le_ramKernel S hv ⟨i,hi,rfl⟩)

theorem Cycle.off_support [Finite V] {L : GKS S →* Module.End k V}
    {z : GKS S → GKS S → V} (C : Cycle L z) (hv : finPlace K ι ∉ S) :
    ∃ b : localGal K ι → V, LC₁ (𝓝) b ∧
      d1 (L.comp (quotientLoc S ι)) b = (fun g h => z (quotientLoc S ι g) (quotientLoc S ι h)) ∧
      (∀ i : localGal K ι, (i : GQp q) ∈ inertia q → b i = z 1 1) ∧
      (∀ g i : localGal K ι, (i : GQp q) ∈ inertia q → b (g*i) = b g) := by
  obtain ⟨F,hF⟩ := localDegree_surjective K ι (Multiplicative.ofAdd 1)
  let D : Degree ((inertia q).subgroupOf (localGal K ι)) F :=
    ⟨localDegree K ι,continuous_localDegree K ι,ker_localDegree K ι,hF⟩
  obtain ⟨b,hb,db,_,h⟩ := C.pull_unramified D (quotientLoc S ι)
    (continuous_quotientLoc S ι) (inertia_quotientLoc S ι hv)
  exact ⟨b,hb,db,h⟩

theorem scalar_primitive [Finite k] {χ : GKS S →* k} {z : GKS S → GKS S → k}
    (act : LC₁ (𝓝) χ) (lc : LC₂ (𝓝) z) (closed : Boundary.d₂ χ z = 0)
    (hv : finPlace K ι ∉ S) :
    ∃ b : localGal K ι → k, LC₁ (𝓝) b ∧
      d₁ (χ.comp (quotientLoc S ι)) b = (fun g h => z (quotientLoc S ι g) (quotientLoc S ι h)) ∧
      (∀ i : localGal K ι, (i : GQp q) ∈ inertia q → b i = z 1 1) ∧
      (∀ g i : localGal K ι, (i : GQp q) ∈ inertia q → b (g*i) = b g) :=
  (scalar_cycle act lc closed).off_support S ι hv

open Selmer.ScalarRealization in
theorem res_off_support {E : Type} [Field E] [Finite E] {χ : GKS S →* E}
    (T : Conditions χ (𝓝)) (U : Conditions (χ.comp (quotientLoc S ι)) (𝓝))
    (hv : finPlace K ι ∉ S) :
    ScalarRealization.res (quotientLoc S ι) T U
      (fun _ => (continuous_quotientLoc S ι).continuousAt) = 0 := by
  obtain ⟨F,hF⟩ := localDegree_surjective K ι (Multiplicative.ofAdd 1)
  let D : Degree ((inertia q).subgroupOf (localGal K ι)) F :=
    ⟨localDegree K ι,continuous_localDegree K ι,ker_localDegree K ι,hF⟩
  exact scalar_res_zero D _ (continuous_quotientLoc S ι) (inertia_quotientLoc S ι hv) T U

end Quotient


section AlmostAll
variable {W : Type}

/-- A uniform identity neighborhood absorbs the image of local inertia. -/
private theorem factors_near {G H : Type} [Group G] [Group H] {U : Set G}
    {z : G → G → W} (hz : ∀ g h i j, i ∈ U → j ∈ U → z (g*i) (h*j) = z g h)
    (r : H →* G) {A : Type} [Group A] (d : H →* A)
    (hU : ∀ i, d i = 1 → r i ∈ U) :
    Factors₂ d (fun x y => z (r x) (r y)) := by
  intro g g' h h' e e'
  have i := hU (g⁻¹*g') (by rw [map_mul,map_inv,e,inv_mul_cancel])
  have j := hU (h⁻¹*h') (by rw [map_mul,map_inv,e',inv_mul_cancel])
  have he := hz (r g) (r h) _ _ i j
  rw [← map_mul,← map_mul,mul_inv_cancel_left,mul_inv_cancel_left] at he
  exact he.symm

theorem eventually_factors_Q {z : GQ → GQ → W} (hz : LC₂ (𝓝) z) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p,
      Factors₂ (absDegree p) (fun g h => z (resQ ι g) (resQ ι h)) := by
  obtain ⟨U,hU,e⟩ := uniform_two hz
  refine (eventually_resQ_mem hU).mono fun p hp ι => factors_near e (resQ ι)
    (absDegree p) ?_
  exact fun i hi => hp ι i (absDegree_eq_one.mp hi)

theorem eventually_factors_K {z : GK K → GK K → W} (hz : LC₂ (𝓝) z) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p,
      Factors₂ (localDegree K ι) (fun g h => z (resK K ι g) (resK K ι h)) := by
  obtain ⟨U,hU,e⟩ := uniform_two hz
  refine (eventually_resK_mem K hU).mono fun p hp ι => factors_near e (resK K ι)
    (localDegree K ι) ?_
  exact fun i hi => hp ι i ((localDegree_eq_one K ι).mp hi)

omit [NumberField K] in
/-- Even a one-cochain which is not a cocycle has finite inertial support
after subtracting its value at the identity. -/
theorem eventually_inertial_value {b : GK K → W} (hb : LC₁ (𝓝) b) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (i : localGal K ι),
      (i : GQp p) ∈ inertia p → b (resK K ι i) = b 1 :=
  eventually_resK_mem K (s := {x | b x = b 1}) (hb 1)

theorem Cycle.eventually_Q [Finite V]
    {L : GQ →* Module.End k V} {z : GQ → GQ → V} (C : Cycle L z) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p,
      ∃ b : GQp p → V, LC₁ (𝓝) b ∧
        d1 (L.comp (resQ ι)) b = (fun g h => z (resQ ι g) (resQ ι h)) ∧
        (∀ i ∈ inertia p, b i = z 1 1) ∧ (∀ g i, i ∈ inertia p → b (g*i) = b g) := by
  refine (eventually_factors_Q C.lc).mono fun p hp ι => ?_
  simpa only [map_one] using (C.pull (resQ ι) (continuous_resQ ι)).absolute (hp ι)

theorem Cycle.eventually_K [Finite V]
    {L : GK K →* Module.End k V} {z : GK K → GK K → V} (C : Cycle L z) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p,
      ∃ b : localGal K ι → V, LC₁ (𝓝) b ∧
        d1 (L.comp (resK K ι)) b = (fun g h => z (resK K ι g) (resK K ι h)) ∧
        (∀ i : localGal K ι, (i : GQp p) ∈ inertia p → b i = z 1 1) ∧
        (∀ g i : localGal K ι, (i : GQp p) ∈ inertia p → b (g*i) = b g) := by
  refine (eventually_factors_K C.lc).mono fun p hp ι => ?_
  simpa only [map_one] using (C.pull (resK K ι) (continuous_resK K ι)).numberField (hp ι)

end AlmostAll


/-- Rational prime cofiniteness implies cofiniteness of the finite places.
This is the finite-fibre argument in OAI's CFT.FrobMatch. -/
theorem residuePrime_cofinite (K : IntermediateField ℚ ℂ) [NumberField K] :
    Tendsto (fun v : FinPlace K => v.resPrime) cofinite cofinite :=
  fun _ hs => Set.Finite.preimage' hs fun p _ =>
    (FinPlace.finite_resPrime K p.val).subset fun _ he => congrArg Subtype.val he

/-- Only finitely many chosen inertia groups can have a nonzero correction. -/
theorem finite_inertial_support {W : Type} [Zero W] {b : GK K → W}
    (hb : LC₁ (𝓝) b) (h1 : b 1 = 0) :
    {v : FinPlace K | ∃ i ∈ inertiaGroup v, b i ≠ 0}.Finite := by
  have he : ∀ᶠ v : FinPlace K in cofinite, ∀ i ∈ inertiaGroup v, b i = 0 := by
    refine ((residuePrime_cofinite K).eventually (eventually_inertial_value hb)).mono ?_
    rintro v hv _ ⟨i,hi,rfl⟩
    exact (hv (pointAt v) i hi).trans h1
  exact (eventually_cofinite.mp he).subset fun _ ⟨i,hi,ne⟩ h => ne (h i hi)

section Scalar
open Selmer.ScalarRealization
variable {E : Type} [Field E] [Finite E] {χ : GK K →* E}

/-- Scalar classes have finite support, simultaneously over the embeddings
above all but finitely many rational primes. The exceptional set can depend
on the class. -/
theorem eventually_res_zero (T : Conditions χ (𝓝)) (x : T.H2) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p)
      (U : Conditions (χ.comp (resK K ι)) (𝓝)),
      ScalarRealization.res (resK K ι) T U (fun _ => (continuous_resK K ι).continuousAt) x = 0 := by
  obtain ⟨z,rfl⟩ := T.cls_surjective x
  obtain ⟨lc,closed⟩ := mem_cycles.mp z.property
  refine (scalar_cycle T.lc lc closed).eventually_K.mono fun p hp ι U => ?_
  obtain ⟨b,hb,db,_⟩ := hp ι
  exact (U.cls_zero (ScalarRealization.pull (resK K ι)
    (fun _ => (continuous_resK K ι).continuousAt) χ z)).mpr ⟨b,hb,db⟩

/-- The support of each archived scalar H² class on the designated places. -/
theorem finite_scalar_support (T : Conditions χ (𝓝)) (x : T.H2)
    (U : ∀ v : FinPlace K, Conditions (χ.comp (resK K (pointAt v))) (𝓝)) :
    {v : FinPlace K | ScalarRealization.res (resK K (pointAt v)) T (U v)
      (fun _ => (continuous_resK K (pointAt v)).continuousAt) x ≠ 0}.Finite := by
  apply eventually_cofinite.mp
  exact ((residuePrime_cofinite K).eventually (eventually_res_zero T x)).mono
    fun v hv => hv (pointAt v) (U v)

end Scalar
end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.Cycle.off_support
#print axioms ECPoints.Global.Procyclic.scalar_primitive
#print axioms ECPoints.Global.Procyclic.res_off_support
#print axioms ECPoints.Global.Procyclic.Cycle.eventually_Q
#print axioms ECPoints.Global.Procyclic.Cycle.eventually_K
#print axioms ECPoints.Global.Procyclic.finite_inertial_support
#print axioms ECPoints.Global.Procyclic.finite_scalar_support
