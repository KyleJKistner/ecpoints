import Selmer.MixedTraceResidual
import Selmer.MixedExcisionSpan

/-!
# Normalization for excision and for the scalar algebra of a switch

Over the field, exactness at the sum of the local H² groups allows one
to test the normalization on just one invariant-one class, for example
the class at p. Alternatively each local H² can be treated separately.
The scalar extension and dual-number traces need only be tested on the
images of local cocycles with field coefficients.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedTrace
open ContinuousFibre ResidualRows Boundary Subcomplex TraceExtension
  ScalarRealization.Compact

variable {k Γ S : Type*} [Field k] [Group Γ] [Fintype S]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {χ₀ : Γ →* k} (σ : ScalarRealization.Data A χ₀ N O)

section Target
variable {C : Type*} [CommRing C] [Algebra k C]

/-- Only local cocycle families with coefficients from the residue field
are tested. The global three-cochain is zero. -/
def OnScalars (t : A.Top C →ₗ[C] C) : Prop :=
  ∀ w : ∀ v, ScalarRealization.cycles (χ₀.comp (A.loc v)) (O v),
    t (change A (algebraMap k C) (0,fun v => (w v).val)) =
      algebraMap k C (σ.base (0,fun v => (w v).val))

theorem onScalars_trace [FiniteDimensional k C] : OnScalars σ (σ.trace C) :=
  fun _ => scalar_value σ _

attribute [local instance] TraceExtension.dual_finite

theorem onScalars_dual [FiniteDimensional k C] : OnScalars σ (σ.dual C) :=
  fun _ => (σ.dual_eq C _).trans (scalar_value σ _)

theorem onScalars_reduced [Finite C] {t : A.Top C →ₗ[C] C} (ht : OnScalars σ t)
    {π : C →+* k} (onto : Function.Surjective π) (split : ∀ a, π (algebraMap k C a) = a)
    (w : ∀ v, ScalarRealization.cycles (χ₀.comp (A.loc v)) (O v)) :
    reducedTrace A onto t (0,fun v => (w v).val) = σ.base (0,fun v => (w v).val) := by
  have right (z : A.Top k) : top A π (change A (algebraMap k C) z) = z := by
    refine Prod.ext ?_ ?_
    · funext g i j; exact split _
    · funext v g i; exact split _
  exact (congrArg (reducedTrace A onto t) (right _).symm).trans
    ((reducedTrace_spec A onto t _).trans ((congrArg π (ht w)).trans (split _)))

end Target

section Exact
variable (H : ScalarRealization.Conditions χ₀ N)
  (L : ∀ v, ScalarRealization.Conditions (χ₀.comp (A.loc v)) (O v))
  (cont : ∀ v g, Filter.Tendsto (A.loc v) (O v g) (N (A.loc v g)))

/-- The local H² functional recovered from a field trace constructed
from ordinary invariants is the prescribed functional itself. -/
theorem invariant_ofLocal (I : ∀ v, (L v).H2 →ₗ[k] k)
    (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (L v) (cont v) a) = 0) :
    ExcisionTrace.Arrow.invariant (ScalarRealization.Data.ofLocal A H L cont I recip) L = I := by
  funext v
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (L v).cls_surjective x
  exact ScalarRealization.Data.ofLocal_inv A H L cont I recip v z

/-- Exactness at local H² identifies the entire kernel of the sum of
invariants with compact boundaries. Agreement on one normalized family
therefore gives agreement on all local cycles, without global H³ vanishing. -/
theorem on_local_of_exact
    (ex : Exact H L cont (ExcisionTrace.Arrow.invariant σ L))
    {t : A.Top k →ₗ[k] k} (ht : Descends A χ₀ t N O)
    (z : ∀ v, ScalarRealization.cycles (χ₀.comp (A.loc v)) (O v))
    (hz : σ.base (0,fun v => (z v).val) = 1) (hu : t (0,fun v => (z v).val) = 1)
    (w : ∀ v, ScalarRealization.cycles (χ₀.comp (A.loc v)) (O v)) :
    t (0,fun v => (w v).val) = σ.base (0,fun v => (w v).val) := by
  let c := σ.base (0,fun v => (w v).val)
  let y := w - c • z
  have e : ((0,fun v => (y v).val) : A.Top k) =
      (0,fun v => (w v).val) - c • ((0,fun v => (z v).val) : A.Top k) := by
    apply Prod.ext
    · simp
    · rfl
  have zero : σ.base (0,fun v => (y v).val) = 0 := by
    rw [e,map_sub,map_smul,hz,smul_eq_mul,mul_one]
    exact sub_self c
  rw [σ.base_local] at zero
  have bd := local_boundary H L cont (ExcisionTrace.Arrow.invariant σ L) ex y zero
  have eq := zero_on_B ht bd
  rw [e,map_sub,map_smul,hu,smul_eq_mul,mul_one,sub_eq_zero] at eq
  exact eq

end Exact

namespace Data.Input

variable {B V W : Type*} [CommRing B] [StarRing B] [Finite B]
  [StarRing k] [Finite k] [AddCommGroup V] [Module B V]
  [AddCommGroup W] [Module k W]
  {L : Γ →* Module.End B V} {L₀ : Γ →* Module.End k W}
  {F : Diagram A L N O} {G : Diagram A L₀ N O}
  {f : Translation.Form B V} {f₀ : Translation.Form k W}
  {χ : Γ →* B} {p : V →+ W}
  {n : ℕ} {ω : Γ →* ZMod n}
  {red : Chart.Transition p f χ f₀ χ₀ L L₀}
  {charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ χ₀ F G}
  {T : Data A ω N O} {hn : 0 < n} {φ : ZMod n →+* B}
  (D : T.Input hn φ red charts)

omit [Finite B] in
include D in
theorem residue_character (g : Γ) : (red.ρ.comp φ) (ω g) = χ₀ g :=
  (congrArg red.ρ (D.character g)).trans (red.char g)

/-- The normalization required by the excision comparison. -/
theorem normalized (lift : LocalLifts T σ (red.ρ.comp φ)) :
    D.model.Normalized σ :=
  on_local T σ hn φ red.surj D.residue_character lift

/-- The per-place criterion stated with the usual local H² maps. There
may also be places where H² is zero, as in the unramified comparison. -/
theorem normalized_of_generators
    (K : ∀ v, ScalarRealization.Conditions (χ₀.comp (A.loc v)) (O v))
    (detect : ∀ v, Function.Injective (ExcisionTrace.Arrow.invariant σ K v))
    (gen : ∀ v, Subsingleton (K v).H2 ∨ ∃ z : cycles (ω.comp (A.loc v)) (O v),
      red.ρ (φ (T.inv v z)) = 1 ∧ σ.inv v (fun g i => red.ρ (φ (z.val g i))) = 1) :
    D.model.Normalized σ := by
  apply D.normalized σ
  apply localLifts_of_generators T σ (red.ρ.comp φ) D.residue_character
  · intro v w hw
    apply ((K v).cls_zero w).mp
    apply detect v
    rw [map_zero]
    exact hw
  · intro v
    rcases gen v with trivial | u
    · left
      intro w
      change ExcisionTrace.Arrow.invariant σ K v ((K v).cls w) = 0
      rw [trivial.elim ((K v).cls w) 0,map_zero]
    · exact Or.inr u

/-- One integral invariant-one class suffices when scalar reciprocity is
exact at local H². No lift of any other local class is required. -/
theorem normalized_at_one (H : ScalarRealization.Conditions χ₀ N)
    (K : ∀ v, ScalarRealization.Conditions (χ₀.comp (A.loc v)) (O v))
    (ex : Exact H K T.cont (ExcisionTrace.Arrow.invariant σ K))
    (v : S) (z : cycles (ω.comp (A.loc v)) (O v))
    (hz : red.ρ (φ (T.inv v z)) = 1)
    (hu : σ.inv v (fun g i => red.ρ (φ (z.val g i))) = 1) :
    D.model.Normalized σ := by
  classical
  let y : ScalarRealization.cycles (χ₀.comp (A.loc v)) (O v) :=
    ⟨_,reduce_cycle (red.ρ.comp φ) D.residue_character v z⟩
  let u : ∀ i, ScalarRealization.cycles (χ₀.comp (A.loc i)) (O i) := Pi.single v y
  have e : ((0,fun i => (u i).val) : A.Top k) =
      A.atPlace v (fun g i => red.ρ (φ (z.val g i))) := by
    refine Prod.ext rfl ?_
    funext i
    by_cases hi : i = v
    · subst i
      simp [u,Sites.atPlace]
      rfl
    · simp [u,Sites.atPlace,hi]
  exact on_local_of_exact σ H K T.cont ex D.model.kill₀ u
    (by rw [e,σ.base_value,hu])
    (by rw [e]; exact (T.reduced_value hn φ red.surj v z).trans hz)

/-- Direct form for the field trace constructed by ofLocal. All arithmetic
hypotheses in this comparison are expressed on ordinary scalar H². -/
theorem normalized_ofLocal (H : ScalarRealization.Conditions χ₀ N)
    (K : ∀ v, ScalarRealization.Conditions (χ₀.comp (A.loc v)) (O v))
    (I : ∀ v, (K v).H2 →ₗ[k] k)
    (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (T.cont v) a) = 0)
    (ex : Exact H K T.cont I) (v : S) (z : cycles (ω.comp (A.loc v)) (O v))
    (hz : red.ρ (φ (T.inv v z)) = 1)
    (hu : I v ((K v).cls ⟨_,reduce_cycle (red.ρ.comp φ) D.residue_character v z⟩) = 1) :
    D.model.Normalized (ScalarRealization.Data.ofLocal A H K T.cont I recip) := by
  refine D.normalized_at_one _ H K ?_ v z hz ?_
  · rw [invariant_ofLocal]
    exact ex
  · exact (ScalarRealization.Data.ofLocal_inv A H K T.cont I recip v
      ⟨_,reduce_cycle (red.ρ.comp φ) D.residue_character v z⟩).trans hu

variable {C U : Type*} [CommRing C] [StarRing C] [Finite C]
  [AddCommGroup U] [Module C U] {L' : Γ →* Module.End C U}
  {J : Diagram A L' N O} {f' : Translation.Form C U} {χ' : Γ →* C} {q : U →+ W}
  {red' : Chart.Transition q f' χ' f₀ χ₀ L' L₀}
  {charts' : Chart.Family q (RingHom.ker red'.ρ) f' χ' f₀ χ₀ J G}
  (D' : MixedModel.Data red' charts')

/-- If both endpoints use a common integral trace, a single local
normalization gives both scalar hypotheses for the marked switch. -/
theorem switch_integral {ψ : ZMod n →+* C} (E : T.Input hn ψ red' charts')
    (norm : D.model.Normalized σ) :
    D.model.Agree E.model ∧ E.model.Normalized σ :=
  ⟨D.agree E, fun w => ((D.agree E) w).trans (norm w)⟩

variable [Algebra k C]

/-- Agreement with the independent field-based trace. For the standard
and dual-number choices the last argument is supplied by onScalars_trace
or onScalars_dual, respectively. -/
theorem agree_scalar (norm : D.model.Normalized σ)
    (split : ∀ a, red'.ρ (algebraMap k C a) = a) (target : OnScalars σ D'.tr) :
    D.model.Agree D' :=
  fun w => (onScalars_reduced σ target red'.surj split w).trans (norm w).symm

/-- The same two hypotheses when the target uses the scalar extension or
dual-number trace with an independent choice of cochain representative. -/
theorem switch_scalar (norm : D.model.Normalized σ)
    (split : ∀ a, red'.ρ (algebraMap k C a) = a) (target : OnScalars σ D'.tr) :
    D.model.Agree D' ∧ D'.Normalized σ :=
  ⟨D.agree_scalar σ D' norm split target,onScalars_reduced σ target red'.surj split⟩

end Data.Input
end Selmer.MixedTrace

#print axioms Selmer.MixedTrace.onScalars_trace
#print axioms Selmer.MixedTrace.onScalars_dual
#print axioms Selmer.MixedTrace.onScalars_reduced
#print axioms Selmer.MixedTrace.invariant_ofLocal
#print axioms Selmer.MixedTrace.on_local_of_exact
#print axioms Selmer.MixedTrace.Data.Input.normalized
#print axioms Selmer.MixedTrace.Data.Input.normalized_of_generators
#print axioms Selmer.MixedTrace.Data.Input.normalized_at_one
#print axioms Selmer.MixedTrace.Data.Input.normalized_ofLocal
#print axioms Selmer.MixedTrace.Data.Input.agree_scalar
#print axioms Selmer.MixedTrace.Data.Input.switch_integral
#print axioms Selmer.MixedTrace.Data.Input.switch_scalar
