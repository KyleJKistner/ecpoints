import MRField.Release.MRGeometry.FreeBasis
import MRField.Release.QADualityBetti
import MRField.Release.ScoutAssembly
import MRField.Release.QADualityActualAdic

/-! # Commuting endomorphisms on the actual Tate coordinates

One invertible transition matrix suffices over every algebraic extension
of the local coefficient field. Everything on the conclusion side uses
the absolute group and the integral period basis fixed in the statement. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 8200
namespace MRGeometry.TateAction
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open Matrix Groups RSys MumfordTate MRScout MRScout.Abelian MRScout.Fields
open QADuality QADuality.Adic
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical TensorProduct
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize

section Central
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Monoid G]
    {D : Type*} [Ring D] (ρ : Representation k G V) (φ : D →+* Module.End k V)
    (c : V ≃ₗ[k] V)

def central : Submodule k (Module.End k V) where
  carrier := {E | ∀ g, Commute E (ρ g)}
  add_mem' := fun x y g => (x g).add_left (y g)
  zero_mem' := fun _ => Commute.zero_left _
  smul_mem' := fun a _ x g => by
    change _ * _ = _ * _
    rw [smul_mul_assoc,mul_smul_comm,(x g).eq]

variable [FiniteDimensional k V]
    (upper : ∀ E, (∀ g, Commute E (ρ g)) → E ∈ Set.range φ)
    (lower : ∀ x g, Commute (c.conj (φ x)) (ρ g))

include upper lower in
theorem invariant (E : Module.End k V) :
    (∀ g, Commute (c.conj E) (ρ g)) ↔ ∀ g, Commute E (ρ g) := by
  have maps (P) (hP : P ∈ central ρ) : c.conj P ∈ central ρ := by
    obtain ⟨x,rfl⟩ := upper P hP
    exact lower x
  let f : central ρ →ₗ[k] central ρ := c.conj.toLinearMap.restrict maps
  have inj : Function.Injective f := fun _ _ e =>
    Subtype.ext (c.conj.injective (congrArg Subtype.val e))
  refine ⟨fun h => ?_,maps E⟩
  obtain ⟨P,e⟩ := LinearMap.surjective_of_injective inj ⟨_,h⟩
  have eq : P.val = E := c.conj.injective (congrArg Subtype.val e)
  exact eq ▸ P.property

end Central

theorem pull {k V G : Type} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    {r s : Representation k G V} (e : V ≃ₗ[k] V)
    (he : ∀ g x, e (r g x) = s g (e x))
    (u : Module.End k V) (hu : ∀ g, Commute u (r g)) :
    ∀ g, Commute (e.conj u) (s g) := by
  intro g
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  change e.conj u (s g (e x)) = s g (e.conj u (e x))
  rw [← he,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,← he]
  exact congrArg e (LinearMap.congr_fun (hu g).eq x)

theorem transport_result {G H k V : Type} [Group G] [Group H] [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {D : Type*} [Ring D]
    (q : G →* H) (sur : Function.Surjective q)
    (R : Representation k H V) (J : Representation k G V) (φ : D →+* Module.End k V)
    (c : V ≃ₗ[k] V) (equiv : ∀ g v, c (R (q g) v) = J g (c v))
    (semi : J.IsSemisimpleRepresentation)
    (upper : ∀ E, (∀ g, Commute E (J g)) → E ∈ Set.range φ)
    (lower : ∀ x g, Commute (φ x) (R g)) :
    R.IsSemisimpleRepresentation ∧
      ∀ E, (∀ g, Commute E (R g)) ↔ E ∈ Set.range φ := by
  have up (x : D) := pull (r := R.comp q) (s := J) c equiv (φ x) (fun g => lower x (q g))
  refine ⟨(ssRep_comp_of_surjective (ρ := R) q sur).mp
    (ssRep_of_injective semi c.toLinearMap c.injective equiv),fun E => ?_⟩
  constructor
  · intro test
    apply upper E
    exact (invariant J φ c upper up E).mp
      (pull (r := R.comp q) (s := J) c equiv E (fun g => test (q g)))
  · rintro ⟨x,rfl⟩
    exact lower x

variable {K : IntermediateField ℚ ℂ} [NumberField K] {A : SAV.AbVar K}
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n} {M : MHS n}
    (ℓ : Nat.Primes) (m : (group A).Mark (Sp.pt (algebraMap K ℂ)) n) (hi : m.Integral)
local notation "G" => SAV.GK K
local notation "B" => CategoryTheory.End (group A)
local notation "R" => ℚ_[ℓ]
local notation "e" => m.int hi
local notation "ρ" => Adic.actual ℓ (m.int hi)
local instance (priority := high) : Algebra ℤ (CategoryTheory.End (group A)) := Ring.toIntAlgebra _

theorem integral (f : B) (g : G) :
    Commute ((QADuality.Periods.matrix A m hi f).map (algebraMap ℤ R)) (ρ g) := by
  apply Adic.matrix_ext ℓ e
  intro x
  rw [← mulVec_mulVec,Adic.actual_eq,← Adic.geometric,← mulVec_mulVec,← Adic.geometric,
    Adic.actual_eq]
  exact congrArg (Adic.coord ℓ e)
    (PTate.ext fun r => on_points_natural A f (SAV.galHom K g) (x.val r))

variable (F : Type) [Field F] [CharZero F] [Algebra ℚ_[ℓ] F]
local notation "j" => algebraMap ℚ_[ℓ] F
local notation "φ" => Betti.action A m hi F

def model : Representation F G (n → F) :=
  Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.toMonoidHom.comp
    ((algebraMap ℚ_[ℓ] F).mapMatrix.toMonoidHom.comp (Adic.actual ℓ (m.int hi)))

local notation "τ" => model ℓ m hi F

omit [CharZero F] in
theorem lower (x : F ⊗[ℤ] B) (g : G) : Commute (φ x) (τ g) := by
  have le : Commute (ScalarMatrix.extend (QADuality.Periods.matrix A m hi) F x) ((ρ g).map j) →
      Commute (φ x) (τ g) := fun he => he.map
    (Matrix.toLinAlgEquiv' : Matrix n n F ≃ₐ[F] _).toRingEquiv.toRingHom
  apply le
  clear le
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact hx.add_left hy
  | tmul a f =>
    rw [ScalarMatrix.extend_tmul]
    have h := (integral ℓ m hi f g).map (RingHom.mapMatrix (m := n) j)
    have eq : ((QADuality.Periods.matrix A m hi f).map (algebraMap ℤ R)).map j =
        (QADuality.Periods.matrix A m hi f).map (algebraMap ℤ F) := by
      ext u v
      simp [algebraMap_int_eq]
    rw [← eq]
    exact h.smul_left a

variable [Algebra.IsAlgebraic ℚ_[ℓ] F] (hc : X.ArithmeticComparison)
local notation "J" => Betti.adic hc ℓ F

theorem upper (h : Realize.Chart X (group A) (Sp.pt (algebraMap K ℂ)) M m.period)
    (u : Module.End F (n → F)) (test : ∀ g, Commute u (J g)) : u ∈ Set.range (φ) := by
  let Q := Matrix.toLinAlgEquiv'.symm u
  have eq : Matrix.toLinAlgEquiv' Q = u := Matrix.toLinAlgEquiv'.apply_symm_apply u
  have mem : Q ∈ Submodule.span F (Realize.betti m F) := by
    apply MRScout.Analytic.commutant A hc m h ℓ
    intro g
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul,map_mul,eq,← Betti.adic_apply hc ℓ F g]
    exact (test g).eq
  obtain ⟨b,hb⟩ := Betti.range A m hi F mem
  exact ⟨b,(congrArg (Matrix.toLinAlgEquiv' : Matrix n n F ≃ₐ[F] _) hb).trans eq⟩

omit [CharZero F] [Algebra.IsAlgebraic ℚ_[ℓ] F] in
theorem relation (rel : Related ℓ e X) :
    ∃ c : (n → F) ≃ₗ[F] (n → F), ∀ g v, c (τ (absolute K g) v) = J g (c v) := by
  obtain ⟨C,hC⟩ := rel
  let Cf := GeneralLinearGroup.map j C
  refine ⟨(GeneralLinearGroup.toLin Cf).toLinearEquiv,?_⟩
  intro g v
  have eq : C.val * ρ (absolute K g) = (X.rhoAdic ℓ g).val * C.val := by
    apply Adic.matrix_ext ℓ e
    intro x
    rw [← mulVec_mulVec,Adic.actual_eq,← mulVec_mulVec]
    exact hC g x
  change C.val.map j *ᵥ ((ρ (absolute K g)).map j *ᵥ v) =
    (X.rhoAdic ℓ g).val.map j *ᵥ (C.val.map j *ᵥ v)
  rw [mulVec_mulVec,mulVec_mulVec,← Matrix.map_mul,← Matrix.map_mul,eq]

include hc in
theorem result (hr : Reductive X.group)
    (h : Realize.Chart X (group A) (Sp.pt (algebraMap K ℂ)) M m.period)
    (rel : Related ℓ e X) : (τ).IsSemisimpleRepresentation ∧
      ∀ E : Module.End F (n → F), (∀ g, Commute E (τ g)) ↔ E ∈ Set.range (φ) := by
  obtain ⟨c,eq⟩ := relation ℓ m hi F hc rel
  exact transport_result (absolute K).toMulEquiv.toMonoidHom (absolute K).surjective
    (τ) J (φ) c eq (MRScout.Commutant.semisimple hc ℓ hr) (upper ℓ m hi F hc h) (lower ℓ m hi F)

end MRGeometry.TateAction
#print axioms MRGeometry.TateAction.transport_result
#print axioms MRGeometry.TateAction.integral
#print axioms MRGeometry.TateAction.model
#print axioms MRGeometry.TateAction.lower
#print axioms MRGeometry.TateAction.upper
#print axioms MRGeometry.TateAction.relation
#print axioms MRGeometry.TateAction.result
