import Bridge.PrimeSites
import Bridge.DetectionRational

/-!
# Transport of scalar invariants to arbitrary rational embeddings

The normalized functional is selected by its value on the restriction
of each global class. To compare kernels one conjugates the continuous
splitting, so no scalar other than that forced by global restriction
needs to be computed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7800

namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open scoped Topology
attribute [local instance] factInterp

theorem proportional {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    (f g : W →ₗ[k] k) (e : ∀ x, f x = 0 ↔ g x = 0) :
    ∃ c : k, c ≠ 0 ∧ ∀ x, c * g x = f x := by
  by_cases h : ∀ x, g x = 0
  · exact ⟨1,one_ne_zero,fun x => by rw [h x,(e x).mpr (h x),mul_zero]⟩
  obtain ⟨x,hx⟩ := not_forall.mp h
  have hf := mt (e x).mp hx
  refine ⟨f x / g x,div_ne_zero hf hx,fun y => ?_⟩
  have hy : g (y - (g y / g x) • x) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hx,sub_self]
  have hz := (e _).mpr hy
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hz
  rw [hz]
  ring

variable (e : Embeddings) {s : Set Nat.Primes} {p : Nat.Primes}
local notation "S" => supQ s
local notation "k" => ZMod p

def toChosen (v : S) : GQp v.val.resPrime →* localGal Bottom (pointAt v.val) :=
  (MonoidHom.id _).codRestrict _ (fun _ => by rw [localGal_bot]; trivial)

theorem continuous_chosen (v : S) : Continuous (toChosen v) :=
  continuous_id.subtype_mk _

theorem kernel_equiv {χ : GKS S →* k} (H : Conditions χ (𝓝))
    (v : S) (z : ScalarRealization.cycles χ (𝓝)) :
    SplitAt (ArithInv.scalar χ) z.val (quotientLoc S (pointAt v.val)) ↔
    SplitAt (ArithInv.scalar χ) z.val (loc e s v.val.resPrime) := by
  let σ := pi s (Detection.move e v)
  let r := quotientLoc S (pointAt v.val)
  let l := loc e s v.val.resPrime
  have hr : Continuous r := continuous_quotientLoc _ _
  have hl : Continuous l := continuous_loc _ _ _
  have C := scalar_cycle H.lc (mem_cycles.mp z.property).1 (mem_cycles.mp z.property).2
  constructor
  · exact C.conjugate_split hr hl (toChosen v) (continuous_chosen v) σ (fun g => by
      rw [MulAut.conj_apply]
      exact (eq_mul_inv_iff_mul_eq.mpr (Detection.move_local e v (toChosen v g)).symm))
  · refine C.conjugate_split hl hr (localGal Bottom (pointAt v.val)).subtype
      continuous_subtype_val σ⁻¹ (fun g => ?_)
    rw [MulAut.conj_apply,inv_inv,mul_assoc]
    exact eq_inv_mul_iff_mul_eq.mpr (Detection.move_local e v g)

variable (hp : p ∈ s) (odd : 2 < p.val)

def localization (v : s) : (globalConditions hp).H2 →ₗ[k] (localConditions e hp v).H2 :=
  ScalarRealization.res (loc e s v.val) (globalConditions hp) (localConditions e hp v)
    (fun _ => (continuous_loc e s _).continuousAt)

theorem res_split {W D G : Type} [Field W] [Group G] [TopologicalSpace G]
    [Group D] [TopologicalSpace D] {χ : G →* W} (H : Conditions χ (𝓝)) (r : D →* G)
    (hr : Continuous r) (L : Conditions (χ.comp r) (𝓝)) (z : ScalarRealization.cycles χ (𝓝)) :
    ScalarRealization.res r H L (fun _ => hr.continuousAt) (H.cls z) = 0 ↔
      SplitAt (ArithInv.scalar χ) z.val r :=
  L.cls_zero (ScalarRealization.pull r (fun _ => hr.continuousAt) χ z)

theorem zero_iff (a : (globalConditions hp).H2) (v : S) :
    tateLocalization S (Detection.away hp) a v = 0 ↔
    localization e hp ((Detection.primeSites e s).symm v) a = 0 := by
  obtain ⟨z,rfl⟩ := (globalConditions hp).cls_surjective a
  have h₁ := res_split (globalConditions hp) (quotientLoc S (pointAt v.val))
    (continuous_quotientLoc _ _) (Procyclic.localConditions S (Detection.away hp) v) z
  have h₂ := res_split (globalConditions hp) (loc e s v.val.resPrime)
    (continuous_loc _ _ _) (localConditions e hp ⟨v.val.resPrime,v.property⟩) z
  exact h₁.trans ((kernel_equiv e (globalConditions hp) v z).trans h₂.symm)

def localLine (v : s) : (localConditions e hp v).H2 ≃ₗ[k] k :=
  LocalCup.coordinate (LocalCup.ofField (Curve.atPrime p v.val))
    (localConditions e hp v) (agree e hp v.val)

include odd in
theorem normalization (v : s) :
    ∃ c : k, c ≠ 0 ∧ ∀ a : (globalConditions hp).H2,
      c * localLine e hp v (localization e hp v a) =
      Cyclic.coordinate S (Detection.away hp) odd (Detection.primeSites e s v)
        (tateLocalization S (Detection.away hp) a (Detection.primeSites e s v)) := by
  let u := Detection.primeSites e s v
  let E := Cyclic.coordinate S (Detection.away hp) odd u
  let r := ScalarRealization.res ((Procyclic.places S).loc u) (globalConditions hp)
    (Procyclic.localConditions S (Detection.away hp) u) ((Procyclic.places S).cont u)
  apply proportional (E.toLinearMap.comp r)
    ((localLine e hp v).toLinearMap.comp (localization e hp v))
  intro a
  change E (r a) = 0 ↔ localLine e hp v (localization e hp v a) = 0
  rw [map_eq_zero_iff _ E.injective,map_eq_zero_iff _ (localLine e hp v).injective]
  have h := zero_iff e hp a (Detection.primeSites e s v)
  rw [Equiv.symm_apply_apply] at h
  exact h

def invariant (odd : 2 < p.val) (v : s) : (localConditions e hp v).H2 →ₗ[k] k :=
  (normalization e hp odd v).choose • (localLine e hp v).toLinearMap

theorem invariant_injective (v : s) : Injective (invariant e hp odd v) :=
  fun _ _ h => (localLine e hp v).injective
    (mul_left_cancel₀ (normalization e hp odd v).choose_spec.1 h)

theorem compatible (v : s) (a : (globalConditions hp).H2) :
    invariant e hp odd v (localization e hp v a) =
      Cyclic.coordinate S (Detection.away hp) odd (Detection.primeSites e s v)
        (tateLocalization S (Detection.away hp) a (Detection.primeSites e s v)) :=
  (normalization e hp odd v).choose_spec.2 a

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.compatible
#print axioms ECPoints.Global.Prime.invariant_injective
