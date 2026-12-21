import Selmer.OldContinuous

/-!
# Old cycles from a contracted complex

A zero old differential gives integral cycles and a basis on every
reduction. The differential vanishes already if the cardinality of
the old first cohomology attains the full size of the source. Thus a
cardinality hypothesis can replace a choice of contracted model.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.OldContinuous
open Filter Boundary ContinuousFibre Reduction ResidualSplitting

variable {R : Type*} [CommRing R]

section Linear
variable {B X Y Z H K : Type*} [AddCommGroup B] [Module R B]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] [AddCommGroup H] [Module R H]
    [AddCommGroup K] [Module R K]
    {d₀ : B →ₗ[R] X} {d₁ : X →ₗ[R] Y} {d₂ : Y →ₗ[R] Z} {D : H →ₗ[R] K}
    (T : Contraction d₀ d₁ d₂ D) (zero : D = 0)

include T in
theorem zero_of_card [Finite H] (size : Nat.card (Cohomology d₀ d₁) = Nat.card H) :
    D = 0 := by
  have h : Nat.card (LinearMap.ker D) = Nat.card H :=
    (Nat.card_congr T.first.toEquiv).symm.trans size
  have onto := ((Nat.bijective_iff_injective_and_card (LinearMap.ker D).subtype).mpr
    ⟨Submodule.subtype_injective _,h⟩).2
  exact LinearMap.ext fun x => by
    obtain ⟨y,rfl⟩ := onto x
    exact y.property

include zero in
theorem closed (x : H) : d₁ (T.i₁ x) = 0 := by
  have e : d₁ (T.i₁ x) = T.i₂ (D x) := LinearMap.congr_fun T.incl x
  rw [e,LinearMap.congr_fun zero x,LinearMap.zero_apply,map_zero]

include zero in
theorem classes (m : Ideal R) : Classes m d₀ d₁ T.i₁ where
  cycle x := by rw [closed T zero]; exact Submodule.zero_mem _
  indep x z h := by
    have e : T.p₁ (T.i₁ x) = x := LinearMap.congr_fun T.retract₁ x
    have a : T.p₁ (d₀ z) = 0 := LinearMap.congr_fun T.proj_bot z
    have b := map_filtration T.p₁ h
    rwa [map_sub,e,a,sub_zero] at b
  span y hy := by
    have e : T.i₁ (T.p₁ y) + d₀ (T.s₁ y) + T.s₂ (d₁ y) = y :=
      LinearMap.congr_fun T.homotopy₁ y
    refine ⟨T.s₁ y,T.p₁ y,?_⟩
    have u : y - (d₀ (T.s₁ y) + T.i₁ (T.p₁ y)) = T.s₂ (d₁ y) := by
      rw [sub_eq_iff_eq_add',add_comm (d₀ _)]
      exact e.symm
    rw [u]
    exact map_filtration T.s₂ hy

end Linear

variable {W Γ S ι : Type*} [AddCommGroup W] [Module R W] [Group Γ]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End R W} {F : Diagram A L N O}
  {K P : Type*} [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]
  {C : ℕ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
  {g : F.Y →ₗ[R] C 0} {d : ∀ i, C i →ₗ[R] C (i+1)} {f : P →ₗ[R] C 0}
  {b : F.Y →ₗ[R] P} {D : (ι → R) →ₗ[R] K} [DecidableEq ι]

namespace Columns

def ofContraction (T : Contraction F.differential₀ F.differential₁ b D) (zero : D = 0) :
    Columns F ι :=
  ofClosed T.i₁ (OldContinuous.closed T zero)

def ofModel (T : Tail.Model F.differential₀ F.differential₁ g d f D) (zero : D = 0) :
    Columns F ι :=
  ofContraction T.low zero

def ofCard [Finite ι] [Finite R] (T : Tail.Model F.differential₀ F.differential₁ g d f D)
    (size : Nat.card (Cohomology F.differential₀ F.differential₁) = Nat.card (ι → R)) :
    Columns F ι :=
  ofModel T (zero_of_card T.low size)

def ofZeroMatrix [Fintype ι]
    (T : Tail.Model F.differential₀ F.differential₁ g d f (action (0 : Matrix ι ι R))) :
    Columns F ι :=
  ofModel T (LinearMap.ext fun x => Matrix.zero_mulVec x)

end Columns

section Lifts

variable [Fintype ι] [Finite R] {m : Ideal R} [m.IsMaximal] {n : ℕ}
    [Module.Projective R F.X] [Module.Projective R F.Y] [∀ i, Module.Projective R (C i)]
    {h : (ι → R) →ₗ[R] F.X}

omit [DecidableEq ι] in
/-- Correct arbitrary residual representatives to genuine integral
cycles without changing their reduction. -/
theorem lift_old (nil : m ^ n = ⊥)
    (z₂ : g ∘ₗ F.differential₁ = 0) (z₃ : d 0 ∘ₗ g = 0)
    (zz : ∀ i, d (i+1) ∘ₗ d i = 0)
    (h₀ : ∀ z, F.differential₀ z ∈ m • (⊤ : Submodule R F.X) →
      z ∈ m • (⊤ : Submodule R F.B))
    (one : Classes m F.differential₀ F.differential₁ h)
    (card : Nat.card (cohomology m F.differential₀ F.differential₁) =
      Nat.card (cohomology m F.differential₁ g))
    (he : Tail.ExactMod m g (d 0)) (hh : ∀ i, Tail.ExactMod m (d i) (d (i+1)))
    (size : Nat.card (Cohomology F.differential₀ F.differential₁) = Nat.card (ι → R)) :
    ∃ a : (ι → R) →ₗ[R] F.X, (∀ x, F.differential₁ (a x) = 0) ∧
      (∀ x, h x - a x ∈ m • (⊤ : Submodule R F.X)) ∧
      ∀ I, Classes I F.differential₀ F.differential₁ a := by
  letI : Finite (R ⧸ m) := Finite.of_surjective (Ideal.Quotient.mk m) Ideal.Quotient.mk_surjective
  have rank := rank_of_card one card
  obtain ⟨k,low⟩ := exists_lowDegrees F.square₀ z₂ h₀ one rank
  obtain ⟨D,_,T,agree,_⟩ :=
    Tail.minimal_model_with_lifts nil F.square₀ z₂ z₃ zz low he hh
  have zero := zero_of_card T.low size
  exact ⟨T.low.i₁,closed T.low zero,agree,classes T.low zero⟩

end Lifts
end Selmer.OldContinuous

#print axioms Selmer.OldContinuous.zero_of_card
#print axioms Selmer.OldContinuous.classes
#print axioms Selmer.OldContinuous.Columns.ofModel
#print axioms Selmer.OldContinuous.lift_old
