import Selmer.OldContinuous

/-!
# A canonical record including the representation

Adjoin the two action coordinates to any auxiliary finite record.
The resulting congruence also records the old global columns and
the continuous symmetric primitive.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.OldContinuous
open Filter Primitive Boundary ContinuousFibre Frobenius

variable {R W Γ S ι : Type*} [CommRing R] [AddCommGroup W] [Module R W] [Group Γ]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End R W} {F : Diagram A L N O}
  {χ : Γ →* R} {Λ G : Type*} [Group Λ] [Group G] {M : Λ → Filter Λ}

abbrev Bundle (R W G : Type*) [CommRing R] [AddCommGroup W] [Module R W] :=
  ((Module.End R W)ˣ × Rˣ) × G

theorem finite_bundle (R W G : Type*) [CommRing R] [AddCommGroup W] [Module R W]
    [Finite R] [Finite W] [Finite G] : Finite (Bundle R W G) := by
  letI : Finite (Module.End R W) := Finite.of_injective
    (fun a : Module.End R W => (a : W → W)) DFunLike.coe_injective
  letI : Finite (Module.End R W)ˣ := Finite.of_injective _ Units.ext
  letI : Finite Rˣ := Finite.of_injective _ Units.ext
  unfold Bundle
  infer_instance

def bundle (L : Γ →* Module.End R W) (χ : Γ →* R) (π : Λ →* Γ) (ρ : Λ →* G) :
    Λ →* Bundle R W G :=
  ((L.toHomUnits.prod χ.toHomUnits).comp π).prod ρ

variable [StarRing R] {f : Translation.Form R W}

namespace Data

variable (D : Data F f χ) (x : Columns F ι)
  (inj : InjectiveH₂ (places F) χ) {t : R} (half : t+t = 1)
  (π : Λ →* Γ) (ρ : Λ →* G)
  (cont : ∀ g, Tendsto π (M g) (N (π g))) (lc : LC₁ M ρ)

include D cont lc in
theorem lc_bundle : LC₁ M (bundle L χ π ρ) := by
  intro g
  have e := (cont g).eventually ((F.act (π g)).and (D.scalar (π g)))
  exact (e.and (lc g)).mono fun _ h =>
    Prod.ext (Prod.ext (Units.ext h.1.1) (Units.ext h.1.2)) h.2

def joint : Recording (inflate (D.signed x inj half) π) (Bundle R W G) :=
  D.record x inj half π (bundle L χ π ρ)
    (fun _ _ e => congrArg (fun y => y.1.1.val) e)
    (fun _ _ e => congrArg (fun y => y.1.2.val) e)

include cont lc in
theorem lc_joint [Fintype ι] : LC₁ M (D.joint x inj half π ρ).π :=
  D.lc_record x inj half π _ _ _ cont (D.lc_bundle π ρ cont lc)

theorem finite_joint [Finite R] [Finite W] [Finite G] [Finite ι] :
    Finite (D.joint x inj half π ρ).Q := by
  letI := finite_bundle R W G
  exact Recording.finite _

theorem joint_recover (g : Λ) :
    let J := D.joint x inj half π ρ
    J.descend.L (J.π g) = L (π g) ∧ J.descend.χ (J.π g) = χ (π g) ∧
      J.descend.x (J.π g) = x.global (π g) ∧ J.descend.b (J.π g) = (D.signed x inj half).b (π g) ∧
      (J.projected (J.π g)).2 = ρ g :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem joint_symmetric : (D.joint x inj half π ρ).descend.Symmetric :=
  Recording.preserves_symmetry _ (fun g => D.symmetric x inj half (π g))

variable {k : Type*} [Field k] [Algebra k R] [FiniteDimensional k R]
    {χ₀ : Γ →* k} (lc₀ : LC₁ N χ₀) (cyclo : ∀ g, χ g = algebraMap k R (χ₀ g))

open ScalarRealization

include D cont lc half cyclo in
theorem finite_of_containment [Finite R] [Finite W] [Finite G] [Fintype ι] [Finite k]
    (T : DirichletCharacters.Data (places F))
    (pt : LinearMap.ker (localization (places F) (conditions F lc₀) (localConditions F lc₀)) →ₗ[k]
      (characters k (places F) →ₗ[k] k))
    (nondeg : Function.Injective pt) (contain : T.AbelianContainment) :
    ∃ (b : Cochain f Γ ι) (m : Recording (inflate b π) (Bundle R W G)),
      b.L = L ∧ b.χ = χ ∧ b.x = x.global ∧ b.Symmetric ∧
      (∀ i j, LC₁ N (fun g => b.b g i j)) ∧
      Finite m.Q ∧ Function.Surjective m.π ∧ LC₁ M m.π ∧
      m.projected.comp m.π = bundle L χ π ρ ∧ inflate m.descend m.π = inflate b π ∧
      m.descend.Symmetric ∧ Nat.card m.Q ≤ Nat.card (Bundle R W G) *
        (Nat.card W ^ Nat.card ι * Nat.card R ^ (Nat.card ι * Nat.card ι)) := by
  letI := finite_bundle R W G
  have h := injective_of_containment F lc₀ T pt nondeg contain cyclo
  exact D.finite_model x h half π (bundle L χ π ρ)
    (fun _ _ e => congrArg (fun y => y.1.1.val) e)
    (fun _ _ e => congrArg (fun y => y.1.2.val) e) cont (D.lc_bundle π ρ cont lc)

end Data
end Selmer.OldContinuous

#print axioms Selmer.OldContinuous.Data.joint
#print axioms Selmer.OldContinuous.Data.lc_joint
#print axioms Selmer.OldContinuous.Data.finite_joint
#print axioms Selmer.OldContinuous.Data.finite_of_containment
