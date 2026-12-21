import Selmer.ProjectiveTablesFibre
import Selmer.Reduction

/-!
# Positive images under arbitrary quotients

An inclusion splits as soon as its columns have independent reductions over
the residue field and its ambient module is projective. This argument uses
the surjection to the residue field in one direction only. The retraction
then detects membership in I times the positive module for *any* ideal I.

The targets of the coefficient changes are specified independently, by
chosen reduced generators. No flatness of the coefficient change is used.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.PositiveQuotient
open Module ProjectiveTables ContinuousFibre

variable {B S M V W ι : Type*} [CommRing B] [CommRing S]
  [AddCommGroup M] [Module B M] [AddCommGroup V] [Module B V]
  [AddCommGroup W] [Module S W]

/-- The retraction is only module-linear, with no equivariance required. -/
def Split (f : M →ₗ[B] V) : Prop := ∃ r : V →ₗ[B] M, r ∘ₗ f = LinearMap.id

theorem Split.injective {f : M →ₗ[B] V} (s : Split f) : Function.Injective f := by
  obtain ⟨r,hr⟩ := s
  exact (show Function.LeftInverse r f from fun x => LinearMap.congr_fun hr x).injective

theorem Split.mem {f : M →ₗ[B] V} (s : Split f) (I : Ideal B) (x : M) :
    x ∈ I • (⊤ : Submodule B M) ↔ f x ∈ I • (⊤ : Submodule B V) := by
  obtain ⟨r,hr⟩ := s
  refine ⟨map_mem I f,fun h => ?_⟩
  have e : r (f x) = x := LinearMap.congr_fun hr x
  rw [← e]
  exact map_mem I r h

theorem Split.range {f : M →ₗ[B] V} (s : Split f) :
    Split (LinearMap.range f).subtype := by
  obtain ⟨r,hr⟩ := s
  refine ⟨f.rangeRestrict ∘ₗ r,LinearMap.ext ?_⟩
  rintro ⟨_,x,rfl⟩
  exact Subtype.ext (congrArg f (LinearMap.congr_fun hr x))

section Residue
variable {k D : Type*} [Field k] [AddCommGroup D] [Module k D]

/-- Lift the residual coordinate functionals simultaneously. The defect of
their composite with the columns is nilpotent, even for infinite bases. -/
theorem split_of_independent [Module.Projective B V]
    {π : B →+* k} (onto : Function.Surjective π) {n : ℕ} (nil : RingHom.ker π ^ n = ⊥)
    (p : V →+ D) (smul : ∀ a v, p (a • v) = π a • p v)
    (b : Basis ι B M) (f : M →ₗ[B] V)
    (ind : LinearIndependent k (fun i => p (f (b i)))) : Split f := by
  let v (i : ι) := p (f (b i))
  obtain ⟨l,hl⟩ := (Finsupp.linearCombination k v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_finsuppLinearCombination.mp ind))
  letI : Module B k := Module.compHom k π
  let q : B →ₗ[B] k :=
    { toFun := π, map_add' := map_add π, map_smul' := map_mul π }
  let red : M →ₗ[B] (ι →₀ k) := (Finsupp.mapRange.linearMap q) ∘ₗ b.repr.toLinearMap
  have sur : Function.Surjective red :=
    (Finsupp.mapRange_surjective π (map_zero π) onto).comp b.repr.surjective
  let c : V →ₗ[B] (ι →₀ k) :=
    { toFun := fun x => l (p x)
      map_add' := by intros; rw [map_add,map_add]
      map_smul' := by intro a x; rw [smul,map_smul]; rfl }
  obtain ⟨r,hr⟩ := Module.projective_lifting_property red c sur
  have eq : red ∘ₗ (r ∘ₗ f) = red := by
    apply b.ext
    intro i
    change (red ∘ₗ r) (f (b i)) = Finsupp.mapRange π (map_zero π) (b.repr (b i))
    rw [hr,Basis.repr_self,Finsupp.mapRange_single,map_one]
    have h : l (Finsupp.linearCombination k v (Finsupp.single i 1)) = Finsupp.single i 1 :=
      LinearMap.congr_fun hl _
    rw [Finsupp.linearCombination_single,one_smul] at h
    exact h
  have ker (x : M) (h : red x = 0) : x ∈ RingHom.ker π • (⊤ : Submodule B M) := by
    have hcoord (i : ι) : b.repr x i ∈ RingHom.ker π :=
      RingHom.mem_ker.mpr (congrArg (fun t : ι →₀ k => t i) h)
    rw [← b.linearCombination_repr x,Finsupp.linearCombination_apply,Finsupp.sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hcoord i) Submodule.mem_top
  have defect (x : M) : x - (r ∘ₗ f) x ∈ RingHom.ker π • (⊤ : Submodule B M) := by
    apply ker
    rw [map_sub,sub_eq_zero]
    exact (LinearMap.congr_fun eq x).symm
  let e := LinearEquiv.ofBijective _ (Reduction.lift_identity nil (r ∘ₗ f) defect)
  exact ⟨e.symm.toLinearMap ∘ₗ r, LinearMap.ext (fun x => e.symm_apply_apply x)⟩

end Residue

/-- Equality with the specified target and the internal kernel formula. -/
structure Descent (ρ : V →+ W) (I : Ideal B) (U : Submodule B V) (T : Submodule S W) : Prop where
  image : ∀ y, y ∈ T ↔ ∃ x ∈ U, ρ x = y
  kernel : ∀ x : U, ρ x.val = 0 ↔ x ∈ I • (⊤ : Submodule B U)

theorem Descent.bot (ρ : V →+ W) (I : Ideal B) :
    Descent ρ I (⊥ : Submodule B V) (⊥ : Submodule S W) := by
  constructor
  · intro y
    simp [Submodule.mem_bot,eq_comm]
  · intro x
    have e : x = 0 := Subtype.ext ((Submodule.mem_bot B).mp x.property)
    rw [e]
    simp

/-- Reduce a spanning family rather than postulating termwise surjectivity. -/
theorem image_of_span {φ : B →+* S} (onto : Function.Surjective φ)
    (ρ : V →+ W) (smul : ∀ a v, ρ (a • v) = φ a • ρ v)
    {U : Submodule B V} {T : Submodule S W}
    (v : ι → V) (gen : Submodule.span B (Set.range v) = U)
    (target : Submodule.span S (Set.range (fun i => ρ (v i))) = T) :
    ∀ y, y ∈ T ↔ ∃ x ∈ U, ρ x = y := by
  letI : RingHomSurjective φ := ⟨onto⟩
  let f : V →ₛₗ[φ] W := { toFun := ρ, map_add' := map_add ρ, map_smul' := smul }
  have he : U.map f = T := by
    rw [← gen,Submodule.map_span,← target,← Set.range_comp]
    rfl
  intro y
  rw [← he]
  exact Submodule.mem_map

theorem span_columns (b : Basis ι B M) (f : M →ₗ[B] V) :
    Submodule.span B (Set.range (fun i => f (b i))) = LinearMap.range f := by
  rw [LinearMap.range_eq_map,← b.span_eq,Submodule.map_span,← Set.range_comp]
  rfl

theorem image_of_columns {M' : Type*} [AddCommGroup M'] [Module S M']
    {φ : B →+* S} (onto : Function.Surjective φ)
    (ρ : V →+ W) (smul : ∀ a v, ρ (a • v) = φ a • ρ v)
    (b : Basis ι B M) (b' : Basis ι S M') (f : M →ₗ[B] V) (f' : M' →ₗ[S] W)
    (cols : ∀ i, ρ (f (b i)) = f' (b' i)) :
    ∀ y, y ∈ LinearMap.range f' ↔ ∃ x ∈ LinearMap.range f, ρ x = y := by
  refine image_of_span onto ρ smul _ (span_columns b f) ?_
  simp only [cols]
  exact span_columns b' f'

theorem Descent.of_split {ρ : V →+ W} {I : Ideal B} {U : Submodule B V} {T : Submodule S W}
    (s : Split U.subtype)
    (ker : ∀ v, ρ v = 0 ↔ v ∈ I • (⊤ : Submodule B V))
    (im : ∀ y, y ∈ T ↔ ∃ x ∈ U, ρ x = y) : Descent ρ I U T :=
  ⟨im, fun x => (ker x.val).trans (s.mem I x).symm⟩

theorem Descent.of_span {φ : B →+* S} (onto : Function.Surjective φ)
    (ρ : V →+ W) (smul : ∀ a v, ρ (a • v) = φ a • ρ v)
    (ker : ∀ v, ρ v = 0 ↔ v ∈ RingHom.ker φ • (⊤ : Submodule B V))
    {U : Submodule B V} {T : Submodule S W} (s : Split U.subtype)
    (v : ι → V) (gen : Submodule.span B (Set.range v) = U)
    (target : Submodule.span S (Set.range (fun i => ρ (v i))) = T) :
    Descent ρ (RingHom.ker φ) U T :=
  .of_split s ker (image_of_span onto ρ smul v gen target)

end Selmer.PositiveQuotient

#print axioms Selmer.PositiveQuotient.split_of_independent
#print axioms Selmer.PositiveQuotient.image_of_columns
#print axioms Selmer.PositiveQuotient.Descent.of_span
