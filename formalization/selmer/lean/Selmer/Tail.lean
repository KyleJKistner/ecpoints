import Selmer.Reduction
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Removing the unbounded acyclic tail

For projective cochains over a ring with nilpotent maximal ideal, residual
exactness in degrees at least three suffices. No splittings in those degrees
are inputs. We split each residual map on its image, lift through the
quotient by projectivity and correct the lift by a nilpotent inverse.
The resulting homotopy runs through *all* higher degrees. Its bottom
projection supplies the fourth term of the model in `Selmer.Reduction`.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.Tail

open Selmer.Reduction
open scoped TensorProduct

variable {R : Type*} [CommRing R] {I : Ideal R} {n : ℕ}
  {P M N : Type*} [AddCommGroup P] [Module R P]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A quotient killed by I, as a module over the residue ring. -/
private def residueModule (L : Submodule R M) (h : I • (⊤ : Submodule R M) ≤ L) :
    Module (R ⧸ I) (M ⧸ L) := by
  letI : SMul (R ⧸ I) (M ⧸ L) :=
    ⟨fun b => QuotientAddGroup.lift I.toAddSubgroup (smulAddHom R (M ⧸ L)) (by
      intro a ha
      apply AddMonoidHom.ext
      intro z
      obtain ⟨x, rfl⟩ := L.mkQ_surjective z
      change a • L.mkQ x = 0
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact h (Submodule.smul_mem_smul (show a ∈ I from ha) Submodule.mem_top)) b⟩
  exact Function.Surjective.moduleLeft (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (fun _ _ => rfl)

/-- Split the map M/ker(f mod I) → N/IN over the residue field, then
lift the desired map N → M/IM. No finite generation is used. -/
private theorem factor_mod [I.IsMaximal] [Module.Projective R N]
    (f : M →ₗ[R] N) (r : M →ₗ[R] M)
    (h : ∀ x, f x ∈ I • (⊤ : Submodule R N) → r x ∈ I • (⊤ : Submodule R M)) :
    ∃ g : N →ₗ[R] M, ∀ x, r x - g (f x) ∈ I • (⊤ : Submodule R M) := by
  let J := I • (⊤ : Submodule R N)
  let K := I • (⊤ : Submodule R M)
  let F := J.mkQ ∘ₗ f
  let L := LinearMap.ker F
  have hL : K ≤ L := by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero J).mpr (map_filtration f hx)
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  letI : Module (R ⧸ I) (M ⧸ L) := residueModule L hL
  letI : Module (R ⧸ I) (N ⧸ J) := residueModule (I := I) J le_rfl
  let e : M ⧸ L →ₗ[R ⧸ I] N ⧸ J := {
    toFun := L.liftQ F le_rfl
    map_add' := map_add _
    map_smul' := by
      intro a x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact map_smul (L.liftQ F le_rfl) b x
  }
  have he : Function.Injective e :=
    (show Function.Injective (L.liftQ F le_rfl) from
      LinearMap.ker_eq_bot.mp (L.ker_liftQ_eq_bot' F rfl))
  obtain ⟨s, hs⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  let s' : N ⧸ J →ₗ[R] M ⧸ L := {
    toFun := s
    map_add' := map_add s
    map_smul' := fun a x => map_smul s (Ideal.Quotient.mk I a) x
  }
  let q := L.liftQ (K.mkQ ∘ₗ r) (by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero K).mpr (h x ((Submodule.Quotient.mk_eq_zero J).mp hx)))
  obtain ⟨g, hg⟩ := Module.projective_lifting_property K.mkQ
    (q ∘ₗ s' ∘ₗ J.mkQ) K.mkQ_surjective
  refine ⟨g, fun x => (Submodule.Quotient.eq K).mp ?_⟩
  have hspec : K.mkQ (g (f x)) = q (s (e (L.mkQ x))) := LinearMap.congr_fun hg (f x)
  have hsec : s (e (L.mkQ x)) = L.mkQ x := LinearMap.congr_fun hs _
  rw [hsec] at hspec
  exact hspec.symm


/-- Every residual cycle is a residual boundary. The strict cochain
identity is recorded separately. -/
def ExactMod (I : Ideal R) (f : P →ₗ[R] M) (d : M →ₗ[R] N) : Prop :=
  ∀ x, d x ∈ I • (⊤ : Submodule R N) → ∃ y, x - f y ∈ I • (⊤ : Submodule R M)

/-- A partial inverse on the image suffices to start the next step. -/
private def OnImage (f : P →ₗ[R] M) (s : M →ₗ[R] P) : Prop :=
  ∀ y, f (s (f y)) = f y

private theorem start [I.IsMaximal] [Module.Projective R M]
    (hI : I ^ n = 0) {f : P →ₗ[R] M}
    (hf : ∀ y, f y ∈ I • (⊤ : Submodule R M) → y ∈ I • (⊤ : Submodule R P)) :
    ∃ s : M →ₗ[R] P, s ∘ₗ f = LinearMap.id := by
  obtain ⟨g, hg⟩ := factor_mod (I := I) f LinearMap.id hf
  let e := LinearEquiv.ofBijective _ (lift_identity hI (g ∘ₗ f) hg)
  exact ⟨e.symm.toLinearMap ∘ₗ g, LinearMap.ext (fun x => e.symm_apply_apply x)⟩

private theorem step [I.IsMaximal] [Module.Projective R N]
    (hI : I ^ n = 0) {f : P →ₗ[R] M} {d : M →ₗ[R] N}
    (z : d ∘ₗ f = 0) (h : ExactMod I f d) {s : M →ₗ[R] P} (hs : OnImage f s) :
    ∃ t : N →ₗ[R] M, OnImage d t ∧ f ∘ₗ s + t ∘ₗ d = LinearMap.id := by
  let r := LinearMap.id - f ∘ₗ s
  have hr (x : M) (hx : d x ∈ I • (⊤ : Submodule R N)) :
      r x ∈ I • (⊤ : Submodule R M) := by
    obtain ⟨y, hy⟩ := h x hx
    have hz : r (f y) = 0 := sub_eq_zero.mpr (hs y).symm
    simpa only [map_sub, hz, sub_zero] using map_filtration r hy
  obtain ⟨g, hg⟩ := factor_mod d r hr
  let F := f ∘ₗ s + g ∘ₗ d
  have hF (x : M) : x - F x ∈ I • (⊤ : Submodule R M) := by
    change x - (f (s x) + g (d x)) ∈ _
    rw [← sub_sub]
    exact hg x
  let e := LinearEquiv.ofBijective _ (lift_identity hI F hF)
  let t := e.symm.toLinearMap ∘ₗ g
  have hz (y : P) : d (f y) = 0 := LinearMap.congr_fun z y
  have ht (x : M) : f (s x) + t (d x) = x := by
    apply e.injective
    rw [map_add]
    change F (f (s x)) + e (e.symm _) = F x
    rw [e.apply_symm_apply]
    change f (s (f (s x))) + g (d (f (s x))) + g (d x) = _
    rw [hs, hz, map_zero, add_zero]
    rfl
  refine ⟨t, ?_, LinearMap.ext ht⟩
  intro x
  simpa only [map_add, hz, zero_add] using congrArg d (ht x)


variable {C : ℕ → Type*} [∀ j, AddCommGroup (C j)] [∀ j, Module R (C j)]

/-- Write C j for cochains of degree j+3. This is a homotopy equivalence
from the tail to P concentrated in degree three, with inclusion f. -/
structure Retraction (f : P →ₗ[R] C 0) (d : ∀ j, C j →ₗ[R] C (j+1)) where
  p : C 0 →ₗ[R] P
  s : ∀ j, C (j+1) →ₗ[R] C j
  closed : d 0 ∘ₗ f = 0
  square : ∀ j, d (j+1) ∘ₗ d j = 0
  retract : p ∘ₗ f = LinearMap.id
  bottom : f ∘ₗ p + s 0 ∘ₗ d 0 = LinearMap.id
  higher : ∀ j, d j ∘ₗ s j + s (j+1) ∘ₗ d (j+1) = LinearMap.id

variable {f : P →ₗ[R] C 0} {d : ∀ j, C j →ₗ[R] C (j+1)}

/-- Unbounded induction. Each choice uses only the preceding partial
inverse. There is neither a top degree nor a uniform rank bound. -/
theorem retract_tail [I.IsMaximal] [∀ j, Module.Projective R (C j)]
    (hI : I ^ n = 0) (z : d 0 ∘ₗ f = 0) (zz : ∀ j, d (j+1) ∘ₗ d j = 0)
    (inj : ∀ x, f x ∈ I • (⊤ : Submodule R (C 0)) → x ∈ I • (⊤ : Submodule R P))
    (h : ExactMod I f (d 0)) (hh : ∀ j, ExactMod I (d j) (d (j+1))) :
    Nonempty (Retraction f d) := by
  obtain ⟨p, hp⟩ := start hI inj
  have hi : OnImage f p := fun x => congrArg f (LinearMap.congr_fun hp x)
  obtain ⟨s, hs, hb⟩ := step hI z h hi
  let X (j : ℕ) := { t : C (j+1) →ₗ[R] C j // OnImage (d j) t }
  have next (j : ℕ) (t : X j) :
      ∃ u : X (j+1), d j ∘ₗ t.val + u.val ∘ₗ d (j+1) = LinearMap.id := by
    obtain ⟨v, hv, he⟩ := step hI (zz j) (hh j) t.property
    exact ⟨⟨v, hv⟩, he⟩
  let T : ∀ j, X j := Nat.rec (motive := X) ⟨s, hs⟩ fun j t => (next j t).choose
  exact ⟨{
    p, s := fun j => (T j).val
    closed := z
    square := zz
    retract := hp
    bottom := by simpa only [T] using hb
    higher := fun j => (next j (T j)).choose_spec
  }⟩

namespace Retraction

variable (T : Retraction f d)

include T in
theorem projective [Module.Projective R (C 0)] : Module.Projective R P :=
  Module.Projective.of_split f T.p T.retract

/-- On cycles, the bottom projection is inverse to the inclusion. -/
theorem fixes (x : C 0) (hx : d 0 x = 0) : f (T.p x) = x := by
  have e : f (T.p x) + T.s 0 (d 0 x) = x := LinearMap.congr_fun T.bottom x
  simpa only [hx, map_zero, add_zero] using e

include T in
theorem image : LinearMap.range f = LinearMap.ker (d 0) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun T.closed y
  · intro hx
    exact ⟨T.p x, T.fixes x hx⟩

include T in
theorem exact (j : ℕ) : LinearMap.range (d j) = LinearMap.ker (d (j+1)) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun (T.square j) y
  · intro hx
    have e : d j (T.s j x) + T.s (j+1) (d (j+1) x) = x :=
      LinearMap.congr_fun (T.higher j) x
    exact ⟨T.s j x, by simpa only [LinearMap.mem_ker.mp hx, map_zero, add_zero] using e⟩

end Retraction


variable {C₀ C₁ C₂ H K U : Type*}
  [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
  [AddCommGroup C₂] [Module R C₂] [AddCommGroup H] [Module R H]
  [AddCommGroup K] [Module R K] [AddCommGroup U] [Module R U]

/-- The lifted residual decompositions in degrees one and two only.
The last condition says that the lifted complement in degree two
meets the residual cycles trivially after reduction. -/
structure LowDegrees (I : Ideal R) (d₀ : C₀ →ₗ[R] C₁) (d₁ : C₁ →ₗ[R] C₂)
    (d₂ : C₂ →ₗ[R] M) (h : H →ₗ[R] C₁) (u : U →ₗ[R] C₁)
    (k : K →ₗ[R] C₂) (v : P →ₗ[R] C₂) : Prop where
  basis₁ : BijectiveMod I (d₀.coprod (h.coprod u))
  basis₂ : BijectiveMod I ((d₁ ∘ₗ u).coprod (k.coprod v))
  cycle₁ : ∀ x, d₁ (h x) ∈ I • (⊤ : Submodule R C₂)
  cycle₂ : ∀ y, d₂ (k y) ∈ I • (⊤ : Submodule R M)
  complement : ∀ y, d₂ (v y) ∈ I • (⊤ : Submodule R M) → y ∈ I • (⊤ : Submodule R P)

variable {d₀ : C₀ →ₗ[R] C₁} {d₁ : C₁ →ₗ[R] C₂} {d₂ : C₂ →ₗ[R] C 0}
  {h : H →ₗ[R] C₁} {u : U →ₗ[R] C₁} {k : K →ₗ[R] C₂} {v : P →ₗ[R] C₂}

namespace LowDegrees

variable (B : LowDegrees I d₀ d₁ d₂ h u k v)

include B in
theorem exact_complement (z₂ : d₂ ∘ₗ d₁ = 0) (he : ExactMod I d₂ (d 0)) :
    ExactMod I (d₂ ∘ₗ v) (d 0) := by
  intro x hx
  obtain ⟨y, hy⟩ := he x hx
  obtain ⟨⟨a, b, c⟩, habc⟩ := B.basis₂.2 y
  have z : d₂ (d₁ (u a)) = 0 := LinearMap.congr_fun z₂ (u a)
  have hm := map_filtration d₂ habc
  simp only [LinearMap.coprod_apply, LinearMap.comp_apply, map_sub, map_add, z, zero_add] at hm
  refine ⟨c, ?_⟩
  have hsum := Submodule.add_mem _ (Submodule.add_mem _ hy hm) (B.cycle₂ b)
  rw [sub_add_sub_cancel, add_comm (d₂ (k b)), ← sub_sub, sub_add_cancel] at hsum
  exact hsum

include B in
theorem truncate [I.IsMaximal] [∀ j, Module.Projective R (C j)]
    (hI : I ^ n = 0) (z₂ : d₂ ∘ₗ d₁ = 0) (z₃ : d 0 ∘ₗ d₂ = 0)
    (zz : ∀ j, d (j+1) ∘ₗ d j = 0)
    (he : ExactMod I d₂ (d 0)) (hh : ∀ j, ExactMod I (d j) (d (j+1))) :
    ∃ T : Retraction (d₂ ∘ₗ v) d, ResidualSplitting I d₀ d₁ (T.p ∘ₗ d₂) h u k v := by
  have z : d 0 ∘ₗ (d₂ ∘ₗ v) = 0 := by
    rw [← LinearMap.comp_assoc, z₃, LinearMap.zero_comp]
  obtain ⟨T⟩ := retract_tail hI z zz B.complement (B.exact_complement z₂ he) hh
  refine ⟨T, B.basis₁, B.basis₂, ?_, B.cycle₁, fun y => map_filtration T.p (B.cycle₂ y)⟩
  rw [LinearMap.comp_assoc, T.retract]
  exact ⟨fun _ hx => hx, fun y => ⟨y, by simp⟩⟩

end LowDegrees

/-- The tail retraction and the finite contraction together. The
top differential of the four-term complex is b. Factoring d₂ through
the split inclusion f keeps track of the actual cochain differential. -/
structure Model (d₀ : C₀ →ₗ[R] C₁) (d₁ : C₁ →ₗ[R] C₂) (d₂ : C₂ →ₗ[R] C 0)
    (d : ∀ j, C j →ₗ[R] C (j+1)) (f : P →ₗ[R] C 0) (D : H →ₗ[R] K) where
  tail : Retraction f d
  b : C₂ →ₗ[R] P
  factor : f ∘ₗ b = d₂
  low : Contraction d₀ d₁ b D

variable {D : H →ₗ[R] K}

namespace Model

variable (T : Model d₀ d₁ d₂ d f D)

/-- The degree-three component of the full contracting homotopy. -/
def s₃ : C 0 →ₗ[R] C₂ := T.low.s₃ ∘ₗ T.tail.p

theorem homotopy₂ :
    T.low.i₂ ∘ₗ T.low.p₂ + d₁ ∘ₗ T.low.s₂ + T.s₃ ∘ₗ d₂ = LinearMap.id := by
  rw [s₃, LinearMap.comp_assoc]
  have hp : T.tail.p ∘ₗ d₂ = T.b := by
    refine (congrArg (fun e => T.tail.p ∘ₗ e) T.factor.symm).trans ?_
    rw [← LinearMap.comp_assoc, T.tail.retract, LinearMap.id_comp]
  rw [hp, T.low.homotopy₂]

theorem homotopy₃ : d₂ ∘ₗ T.s₃ + T.tail.s 0 ∘ₗ d 0 = LinearMap.id := by
  have hs : d₂ ∘ₗ T.low.s₃ = f := by
    refine (congrArg (fun e => e ∘ₗ T.low.s₃) T.factor.symm).trans ?_
    rw [LinearMap.comp_assoc, T.low.homotopy₃, LinearMap.comp_id]
  rw [s₃, ← LinearMap.comp_assoc, hs, T.tail.bottom]

theorem incl_top : d₂ ∘ₗ T.low.i₂ = 0 := by
  refine (congrArg (fun e => e ∘ₗ T.low.i₂) T.factor.symm).trans ?_
  rw [LinearMap.comp_assoc, T.low.incl_top, LinearMap.comp_zero]

include T in
theorem exact₃ : LinearMap.range d₂ = LinearMap.ker (d 0) := by
  rw [← T.tail.image, ← T.factor]
  apply LinearMap.range_comp_of_range_eq_top
  exact LinearMap.range_eq_top.mpr fun x => ⟨T.low.s₃ x, LinearMap.congr_fun T.low.homotopy₃ x⟩

theorem ker_eq : LinearMap.ker d₂ = LinearMap.ker T.b := by
  refine (congrArg LinearMap.ker T.factor.symm).trans ?_
  exact LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr
    (LinearMap.injective_of_comp_eq_id _ _ T.tail.retract))

end Model


section Main

variable [I.IsMaximal] [∀ j, Module.Projective R (C j)]
  [Module.Projective R C₁] [Module.Projective R C₂]

/-- The two-term model of an unbounded-above cochain complex, with
the prescribed representatives after reduction in both degrees. -/
theorem minimal_model_with_lifts
    (hI : I ^ n = 0) (z₁ : d₁ ∘ₗ d₀ = 0) (z₂ : d₂ ∘ₗ d₁ = 0)
    (z₃ : d 0 ∘ₗ d₂ = 0) (zz : ∀ j, d (j+1) ∘ₗ d j = 0)
    (B : LowDegrees I d₀ d₁ d₂ h u k v)
    (he : ExactMod I d₂ (d 0)) (hh : ∀ j, ExactMod I (d j) (d (j+1))) :
    ∃ D : H →ₗ[R] K, (∀ x, D x ∈ I • (⊤ : Submodule R K)) ∧
      ∃ T : Model d₀ d₁ d₂ d (d₂ ∘ₗ v) D,
        (∀ x, h x - T.low.i₁ x ∈ I • (⊤ : Submodule R C₁)) ∧
        (∀ y, k y - T.low.i₂ y ∈ I • (⊤ : Submodule R C₂)) := by
  obtain ⟨T, S⟩ := B.truncate hI z₂ z₃ zz he hh
  letI : Module.Projective R P := T.projective
  have z : (T.p ∘ₗ d₂) ∘ₗ d₁ = 0 := by rw [LinearMap.comp_assoc, z₂, LinearMap.comp_zero]
  obtain ⟨D, hD, L, hi⟩ := Reduction.minimal_model_with_lifts hI z₁ z S
  have hf : (d₂ ∘ₗ v) ∘ₗ (T.p ∘ₗ d₂) = d₂ :=
    LinearMap.ext fun x => T.fixes _ (LinearMap.congr_fun z₃ x)
  exact ⟨D, hD, ⟨T, _, hf, L⟩, hi⟩

/-- Square matrix version for the full cochains. -/
theorem minimal_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : (ι → R) →ₗ[R] C₁} {k : (ι → R) →ₗ[R] C₂}
    (hI : I ^ n = 0) (z₁ : d₁ ∘ₗ d₀ = 0) (z₂ : d₂ ∘ₗ d₁ = 0)
    (z₃ : d 0 ∘ₗ d₂ = 0) (zz : ∀ j, d (j+1) ∘ₗ d j = 0)
    (B : LowDegrees I d₀ d₁ d₂ h u k v)
    (he : ExactMod I d₂ (d 0)) (hh : ∀ j, ExactMod I (d j) (d (j+1))) :
    ∃ A : Matrix ι ι R, A.map (Ideal.Quotient.mk I) = 0 ∧
      ∃ T : Model d₀ d₁ d₂ d (d₂ ∘ₗ v) (action A),
        ∀ x, h x - T.low.i₁ x ∈ I • (⊤ : Submodule R C₁) := by
  obtain ⟨T, S⟩ := B.truncate hI z₂ z₃ zz he hh
  letI : Module.Projective R P := T.projective
  have z : (T.p ∘ₗ d₂) ∘ₗ d₁ = 0 := by rw [LinearMap.comp_assoc, z₂, LinearMap.comp_zero]
  obtain ⟨A, hA, L, hi⟩ := Reduction.minimal_matrix hI z₁ z S
  have hf : (d₂ ∘ₗ v) ∘ₗ (T.p ∘ₗ d₂) = d₂ :=
    LinearMap.ext fun x => T.fixes _ (LinearMap.congr_fun z₃ x)
  exact ⟨A, hA, ⟨T, _, hf, L⟩, hi⟩

end Main


section Coefficients

variable (A : Type*) [CommRing A] [Algebra R A]

private theorem ext_comp (g : M →ₗ[R] N) (l : P →ₗ[R] M) :
    extend A (g ∘ₗ l) = extend A g ∘ₗ extend A l := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  rfl

private theorem ext_zero : extend A (0 : M →ₗ[R] N) = 0 := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  simp

private theorem ext_id : extend A (LinearMap.id : M →ₗ[R] M) = LinearMap.id :=
  TensorProduct.AlgebraTensorModule.map_id

private theorem ext_add (g l : M →ₗ[R] N) :
    extend A (g + l) = extend A g + extend A l :=
  TensorProduct.AlgebraTensorModule.map_add_right _ _ _

/-- Extension of the entire homotopy, including its infinite tail. -/
def Retraction.baseChange (T : Retraction f d) :
    Retraction (C := fun j => A ⊗[R] C j) (extend A f) (fun j => extend A (d j)) where
  p := extend A T.p
  s j := extend A (T.s j)
  closed := by rw [← ext_comp, T.closed, ext_zero]
  square j := by rw [← ext_comp, T.square, ext_zero]
  retract := by rw [← ext_comp, T.retract, ext_id]
  bottom := by rw [← ext_comp, ← ext_comp, ← ext_add, T.bottom, ext_id]
  higher j := by rw [← ext_comp, ← ext_comp, ← ext_add, T.higher, ext_id]

/-- No flatness condition on A. -/
def Model.baseChange (T : Model d₀ d₁ d₂ d f D) :
    Model (C := fun j => A ⊗[R] C j) (extend A d₀) (extend A d₁) (extend A d₂)
      (fun j => extend A (d j)) (extend A f) (extend A D) where
  tail := T.tail.baseChange A
  b := extend A T.b
  factor := by rw [← ext_comp, T.factor]
  low := T.low.baseChange A

private def cohomologyEquiv (l : P →ₗ[R] M) {a : M →ₗ[R] N} {b : M →ₗ[R] K}
    (he : LinearMap.ker a = LinearMap.ker b) : Cohomology l a ≃ₗ[R] Cohomology l b := by
  let transport (L L' : Submodule R M) (h : L = L') :
      (L ⧸ (LinearMap.range l).comap L.subtype) ≃ₗ[R]
      (L' ⧸ (LinearMap.range l).comap L'.subtype) := by
    subst L'
    exact LinearEquiv.refl _ _
  exact transport _ _ he

def Model.second (T : Model d₀ d₁ d₂ d f D) :
    Cohomology d₁ d₂ ≃ₗ[R] K ⧸ LinearMap.range D :=
  (cohomologyEquiv d₁ T.ker_eq).trans T.low.second

/-- H² is taken on the original, untruncated cochains after any
specialization. The same matrix is specialized entry by entry. -/
def Model.specializedCoker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι R} (T : Model d₀ d₁ d₂ d f (action B)) :
    Cohomology (extend A d₁) (extend A d₂) ≃ₗ[A]
      (ι → A) ⧸ LinearMap.range (action (B.map (algebraMap R A))) :=
  (cohomologyEquiv (extend A d₁) (T.baseChange A).ker_eq).trans
    (T.low.specializedCoker A)

end Coefficients

end Selmer.Tail

#print axioms Selmer.Tail.retract_tail
#print axioms Selmer.Tail.Retraction.exact
#print axioms Selmer.Tail.LowDegrees.truncate
#print axioms Selmer.Tail.minimal_model_with_lifts
#print axioms Selmer.Tail.minimal_matrix
#print axioms Selmer.Tail.Model.homotopy₂
#print axioms Selmer.Tail.Model.homotopy₃
#print axioms Selmer.Tail.Model.exact₃
#print axioms Selmer.Tail.Model.baseChange
#print axioms Selmer.Tail.Model.second
#print axioms Selmer.Tail.Model.specializedCoker
