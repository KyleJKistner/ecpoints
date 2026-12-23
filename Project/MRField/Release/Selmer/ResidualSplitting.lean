import MRField.Release.Selmer.Tail
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Low-degree splittings from residual cohomology

Choose a basis of the quotient by the residual cycles and lift its
vectors. The resulting direct sum is free over the original ring,
without a dimension bound on the cochain modules. The differential
sends these lifts to representatives of a basis of the boundaries in
the next degree. The choices of cohomology representatives are separate
and may be specified in advance in degree one.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualSplitting

open Reduction
variable {R M N H U : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup H] [Module R H] [AddCommGroup U] [Module R U]

/-- Cochains whose reduction is closed. -/
def cycles (I : Ideal R) (d : M →ₗ[R] N) : Submodule R M :=
  (I • (⊤ : Submodule R N)).comap d

/-- The quotient by the preimage of the residual cycles is killed by I.
Use the quotient scalar construction from the tail argument. -/
private def onQuotient (I : Ideal R) (d : M →ₗ[R] N) :
    Module (R ⧸ I) (M ⧸ cycles I d) := by
  let L := cycles I d
  letI : SMul (R ⧸ I) (M ⧸ L) :=
    ⟨fun b => QuotientAddGroup.lift I.toAddSubgroup (smulAddHom R (M ⧸ L)) (by
      intro a ha
      apply AddMonoidHom.ext
      intro z
      obtain ⟨x,rfl⟩ := L.mkQ_surjective z
      change a • L.mkQ x = 0
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change d (a • x) ∈ I • (⊤ : Submodule R N)
      rw [map_smul]
      exact Submodule.smul_mem_smul (show a ∈ I from ha) Submodule.mem_top) b⟩
  exact Function.Surjective.moduleLeft (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (fun _ _ => rfl)

/-- The two complement conditions expressed before passing to quotients. -/
structure Sections (I : Ideal R) (d : M →ₗ[R] N) (u : U →ₗ[R] M) : Prop where
  indep : ∀ y, d (u y) ∈ I • (⊤ : Submodule R N) → y ∈ I • (⊤ : Submodule R U)
  span : ∀ x, ∃ y, d (x - u y) ∈ I • (⊤ : Submodule R N)

private theorem finsupp_mem {α : Type*} (I : Ideal R) (x : α →₀ R)
    (hx : ∀ i, x i ∈ I) : x ∈ I • (⊤ : Submodule R (α →₀ R)) := by
  rw [← x.sum_single]
  apply Submodule.sum_mem
  intro i _
  have he : Finsupp.single i (x i) = x i • (Finsupp.single i (1 : R)) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [he]
  exact Submodule.smul_mem_smul (hx i) Submodule.mem_top

theorem sections_exist (I : Ideal R) [I.IsMaximal] (d : M →ₗ[R] N) :
    ∃ α : Set (M ⧸ cycles I d), ∃ u : (α →₀ R) →ₗ[R] M, Sections I d u := by
  let L := cycles I d
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  letI : Module (R ⧸ I) (M ⧸ L) := onQuotient I d
  let α := Module.Basis.ofVectorSpaceIndex (R ⧸ I) (M ⧸ L)
  let b := Module.Basis.ofVectorSpace (R ⧸ I) (M ⧸ L)
  choose v hv using fun i : α => L.mkQ_surjective (b i)
  let u := Finsupp.linearCombination R v
  let π := Ideal.Quotient.mk I
  have he (x : α →₀ R) :
      b.repr (L.mkQ (u x)) = Finsupp.mapRange π (map_zero π) x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, Finsupp.mapRange_add (map_add π)]
    | single i r =>
      rw [Finsupp.mapRange_single]
      change b.repr (L.mkQ (Finsupp.linearCombination R v (Finsupp.single i r))) = _
      rw [Finsupp.linearCombination_single, map_smul, hv]
      change b.repr (π r • b i) = _
      rw [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨α,u,?_,?_⟩
  · intro y hy
    have hz : L.mkQ (u y) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hy
    have h := he y
    rw [hz, map_zero] at h
    exact finsupp_mem I y fun i => Ideal.Quotient.eq_zero_iff_mem.mp
      (congrArg (fun z => z i) h.symm)
  · intro x
    obtain ⟨y,hy⟩ := Finsupp.mapRange_surjective π (map_zero π)
      Ideal.Quotient.mk_surjective (b.repr (L.mkQ x))
    refine ⟨y, ?_⟩
    exact (Submodule.Quotient.eq L).mp (b.repr.injective ((he y).trans hy).symm)


/-- A free lift of a complement of the kernel of the reduced d. -/
abbrev Complement (I : Ideal R) [I.IsMaximal] (d : M →ₗ[R] N) :=
  ↥(sections_exist I d).choose →₀ R

def sectionMap (I : Ideal R) [I.IsMaximal] (d : M →ₗ[R] N) :
    Complement I d →ₗ[R] M := (sections_exist I d).choose_spec.choose

theorem sectionMap_spec (I : Ideal R) [I.IsMaximal] (d : M →ₗ[R] N) :
    Sections I d (sectionMap I d) := (sections_exist I d).choose_spec.choose_spec

variable {P : Type*} [AddCommGroup P] [Module R P]

/-- A family of representatives for the residual cohomology classes.
Neither a splitting of the residual cocycles nor lifts of boundary
bases occur in the input. -/
structure Classes (I : Ideal R) (a : P →ₗ[R] M) (d : M →ₗ[R] N)
    (h : H →ₗ[R] M) : Prop where
  cycle : ∀ x, d (h x) ∈ I • (⊤ : Submodule R N)
  indep : ∀ x z, h x - a z ∈ I • (⊤ : Submodule R M) → x ∈ I • (⊤ : Submodule R H)
  span : ∀ y, d y ∈ I • (⊤ : Submodule R N) →
    ∃ z x, y - (a z + h x) ∈ I • (⊤ : Submodule R M)

variable {I : Ideal R} {a : P →ₗ[R] M} {d : M →ₗ[R] N}
  {h : H →ₗ[R] M} {u : U →ₗ[R] M}

private theorem prod_mem {x : M} {y : N}
    (hx : x ∈ I • (⊤ : Submodule R M)) (hy : y ∈ I • (⊤ : Submodule R N)) :
    (x,y) ∈ I • (⊤ : Submodule R (M × N)) := by
  have ha := map_filtration (LinearMap.inl R M N) hx
  have hb := map_filtration (LinearMap.inr R M N) hy
  simpa using Submodule.add_mem _ ha hb

/-- A lift of the previous boundary basis, a cohomology basis and
the next lifted complement give residual coordinates. -/
theorem Classes.with_sections (C : Classes I a d h) (S : Sections I d u)
    (sq : d ∘ₗ a = 0)
    (inj : ∀ z, a z ∈ I • (⊤ : Submodule R M) → z ∈ I • (⊤ : Submodule R P)) :
    BijectiveMod I (a.coprod (h.coprod u)) := by
  constructor
  · rintro ⟨z,x,y⟩ hsum
    change a z + (h x + u y) ∈ I • (⊤ : Submodule R M) at hsum
    have hz : d (a z) = 0 := LinearMap.congr_fun sq z
    have hd := map_filtration d hsum
    rw [map_add, map_add, hz, zero_add] at hd
    have hy : y ∈ I • (⊤ : Submodule R U) := S.indep y (by
      simpa only [add_sub_cancel_left] using Submodule.sub_mem _ hd (C.cycle x))
    have hx : x ∈ I • (⊤ : Submodule R H) := C.indep x (-z) (by
      rw [map_neg, sub_neg_eq_add, add_comm]
      simpa only [← add_assoc, add_sub_cancel_right] using
        Submodule.sub_mem _ hsum (map_filtration u hy))
    refine prod_mem (inj z ?_) (prod_mem hx hy)
    simpa only [add_sub_cancel_right] using Submodule.sub_mem _ hsum
      (Submodule.add_mem _ (map_filtration h hx) (map_filtration u hy))
  · intro y
    obtain ⟨w,hw⟩ := S.span y
    obtain ⟨z,x,hzx⟩ := C.span _ hw
    refine ⟨(z,x,w), ?_⟩
    change y - (a z + (h x + u w)) ∈ _
    rw [← add_assoc, add_comm, ← sub_sub]
    exact hzx

/-- Passing to the chosen complement in the source of a preserves
the space of residual boundaries. -/
theorem Classes.restrict {V : Type*} [AddCommGroup V] [Module R V]
    {v : V →ₗ[R] P} (C : Classes I a d h) (S : Sections I a v) :
    Classes I (a ∘ₗ v) d h where
  cycle := C.cycle
  indep x z := C.indep x (v z)
  span y hy := by
    obtain ⟨z,x,hzx⟩ := C.span y hy
    obtain ⟨w,hw⟩ := S.span z
    refine ⟨w,x,?_⟩
    rw [map_sub] at hw
    convert Submodule.add_mem _ hzx hw using 1
    rw [LinearMap.comp_apply]
    abel

variable {C₀ C₁ C₂ C₃ K : Type*}
  [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
  [AddCommGroup C₂] [Module R C₂] [AddCommGroup C₃] [Module R C₃]
  [AddCommGroup K] [Module R K]
  {d₀ : C₀ →ₗ[R] C₁} {d₁ : C₁ →ₗ[R] C₂} {d₂ : C₂ →ₗ[R] C₃}
  {h₁ : H →ₗ[R] C₁} {h₂ : K →ₗ[R] C₂}

/-- This is the low-degree splitting needed by the tail cancellation.
Both choices of cohomology representatives may be fixed in advance. -/
theorem lowDegrees [I.IsMaximal] (z₁ : d₁ ∘ₗ d₀ = 0) (z₂ : d₂ ∘ₗ d₁ = 0)
    (h₀ : ∀ z, d₀ z ∈ I • (⊤ : Submodule R C₁) → z ∈ I • (⊤ : Submodule R C₀))
    (one : Classes I d₀ d₁ h₁) (two : Classes I d₁ d₂ h₂) :
    Tail.LowDegrees I d₀ d₁ d₂ h₁ (sectionMap I d₁) h₂ (sectionMap I d₂) where
  basis₁ := one.with_sections (sectionMap_spec I d₁) z₁ h₀
  basis₂ := (two.restrict (sectionMap_spec I d₁)).with_sections (sectionMap_spec I d₂)
    (by rw [← LinearMap.comp_assoc, z₂, LinearMap.zero_comp])
    (sectionMap_spec I d₁).indep
  cycle₁ := one.cycle
  cycle₂ := two.cycle
  complement := (sectionMap_spec I d₂).indep


/-- Residual boundaries, viewed inside the inverse image of the
residual cycles. When d ∘ a = 0, this is exactly a(P) + I M. -/
def boundaries (I : Ideal R) (a : P →ₗ[R] M) (d : M →ₗ[R] N) :
    Submodule R (cycles I d) :=
  (LinearMap.range a ⊔ I • (⊤ : Submodule R M)).comap (cycles I d).subtype

/-- Cohomology of the reduced complex, in representatives. -/
abbrev cohomology (I : Ideal R) (a : P →ₗ[R] M) (d : M →ₗ[R] N) :=
  ↥(cycles I d) ⧸ boundaries I a d

abbrev residue (I : Ideal R) (H : Type*) [AddCommGroup H] [Module R H] :=
  H ⧸ (I • (⊤ : Submodule R H))

theorem class_zero {x : cycles I d} :
    (boundaries I a d).mkQ x = 0 ↔
      ∃ z, x.val - a z ∈ I • (⊤ : Submodule R M) := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, boundaries, Submodule.mem_comap,
    Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨z,rfl⟩,y,hy,hz⟩
    refine ⟨z, ?_⟩
    change a z + y = x.val at hz
    rwa [← hz, add_sub_cancel_left]
  · rintro ⟨z,hz⟩
    exact ⟨a z, ⟨z,rfl⟩, _, hz, add_sub_cancel _ _⟩

theorem class_eq {x y : cycles I d} :
    (boundaries I a d).mkQ x = (boundaries I a d).mkQ y ↔
      ∃ z, x.val - (a z + y.val) ∈ I • (⊤ : Submodule R M) := by
  rw [← sub_eq_zero, ← map_sub, class_zero]
  simp only [Submodule.coe_sub, sub_sub, add_comm y.val]

/-- The coordinate map to cohomology. -/
def Classes.classMap (C : Classes I a d h) : H →ₗ[R] cohomology I a d :=
  (boundaries I a d).mkQ ∘ₗ h.codRestrict (cycles I d) C.cycle

theorem Classes.kernel (C : Classes I a d h) :
    LinearMap.ker C.classMap = I • (⊤ : Submodule R H) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨z,hz⟩ := class_zero.mp (LinearMap.mem_ker.mp hx)
    exact C.indep x z hz
  · intro x hx
    apply LinearMap.mem_ker.mpr
    exact class_zero.mpr ⟨0, by
      change h x - a 0 ∈ _
      rw [map_zero, sub_zero]
      exact map_filtration h hx⟩

theorem Classes.onto (C : Classes I a d h) : Function.Surjective C.classMap := by
  intro z
  obtain ⟨x,rfl⟩ := (boundaries I a d).mkQ_surjective z
  obtain ⟨u,y,huy⟩ := C.span x.val x.property
  exact ⟨y, (class_eq.mpr ⟨u,huy⟩).symm⟩

/-- The class conditions identify the reduced coordinate module with
the actual cohomology of the residue complex. -/
def Classes.equiv (C : Classes I a d h) :
    residue I H ≃ₗ[R] cohomology I a d :=
  (Submodule.quotEquivOfEq _ _ C.kernel.symm).trans
    (C.classMap.quotKerEquivOfSurjective C.onto)

/-- Lift an arbitrary residual cohomology basis through the quotient
of the residual cycles by boundaries. -/
theorem exists_classes [Module.Projective R H]
    (e : residue I H ≃ₗ[R] cohomology I a d) :
    ∃ k : H →ₗ[R] M, Classes I a d k := by
  let J := I • (⊤ : Submodule R H)
  let B := boundaries I a d
  obtain ⟨t,ht⟩ := Module.projective_lifting_property B.mkQ
    (e.toLinearMap ∘ₗ J.mkQ) B.mkQ_surjective
  have he (x : H) : B.mkQ (t x) = e (J.mkQ x) := LinearMap.congr_fun ht x
  refine ⟨(cycles I d).subtype ∘ₗ t, fun x => (t x).property, ?_, ?_⟩
  · intro x z hx
    have hz : B.mkQ (t x) = 0 := class_zero.mpr ⟨z,hx⟩
    rw [he, LinearEquiv.map_eq_zero_iff] at hz
    exact (Submodule.Quotient.mk_eq_zero J).mp hz
  · intro y hy
    let c : cycles I d := ⟨y,hy⟩
    obtain ⟨v, hv⟩ := e.surjective (B.mkQ c)
    obtain ⟨x,rfl⟩ := J.mkQ_surjective v
    obtain ⟨z,hz⟩ := class_eq.mp ((he x).trans hv).symm
    exact ⟨z,x,hz⟩

/-- The equality of the two residual ranks is stated as existence of
a linear equivalence. A particular isomorphism and the degree-two lifts
need not have been chosen. -/
theorem exists_lowDegrees [I.IsMaximal] [Module.Projective R H]
    (z₁ : d₁ ∘ₗ d₀ = 0) (z₂ : d₂ ∘ₗ d₁ = 0)
    (h₀ : ∀ z, d₀ z ∈ I • (⊤ : Submodule R C₁) → z ∈ I • (⊤ : Submodule R C₀))
    (one : Classes I d₀ d₁ h₁)
    (rank : Nonempty (cohomology I d₀ d₁ ≃ₗ[R] cohomology I d₁ d₂)) :
    ∃ k : H →ₗ[R] C₂, Tail.LowDegrees I d₀ d₁ d₂ h₁ (sectionMap I d₁) k (sectionMap I d₂) := by
  obtain ⟨e⟩ := rank
  obtain ⟨k,hk⟩ := exists_classes (one.equiv.trans e)
  exact ⟨k,lowDegrees z₁ z₂ h₀ one hk⟩


/-- Residual cohomology is killed by the maximal ideal. -/
theorem smul_class_zero (r : R) (hr : r ∈ I) (z : cohomology I a d) : r • z = 0 := by
  obtain ⟨x,rfl⟩ := (boundaries I a d).mkQ_surjective z
  rw [← map_smul, class_zero]
  exact ⟨0, by rw [map_zero, sub_zero]; exact Submodule.smul_mem_smul hr Submodule.mem_top⟩

/-- The scalar action of the residue field on cohomology. -/
def onCohomology (I : Ideal R) (a : P →ₗ[R] M) (d : M →ₗ[R] N) :
    Module (R ⧸ I) (cohomology I a d) := by
  letI : SMul (R ⧸ I) (cohomology I a d) :=
    ⟨fun b => QuotientAddGroup.lift I.toAddSubgroup (smulAddHom R (cohomology I a d)) (by
      intro r hr
      exact AddMonoidHom.ext (smul_class_zero r hr)) b⟩
  exact Function.Surjective.moduleLeft (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (fun _ _ => rfl)

attribute [local instance] onCohomology

/-- In finite residue characteristic, the numerical Euler characteristic
suffices. No a priori finiteness assumption on the degree-two cohomology
or on any of the cochain modules is required. -/
theorem rank_of_card [I.IsMaximal] [Finite (R ⧸ I)] [Finite H]
    (one : Classes I d₀ d₁ h₁)
    (card : Nat.card (cohomology I d₀ d₁) = Nat.card (cohomology I d₁ d₂)) :
    Nonempty (cohomology I d₀ d₁ ≃ₗ[R] cohomology I d₁ d₂) := by
  let A := cohomology I d₀ d₁
  let B := cohomology I d₁ d₂
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  letI : Finite A := Finite.of_surjective _ one.onto
  letI : Finite B := (Nat.card_pos_iff.mp (show 0 < Nat.card B by
    rw [← show Nat.card A = Nat.card B from card]
    exact Nat.card_pos)).2
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype B := Fintype.ofFinite B
  letI : Fintype (R ⧸ I) := Fintype.ofFinite _
  letI : Module.Finite (R ⧸ I) A := Module.Finite.of_finite
  letI : Module.Finite (R ⧸ I) B := Module.Finite.of_finite
  have h : Module.finrank (R ⧸ I) A = Module.finrank (R ⧸ I) B := by
    apply Nat.pow_right_injective (Fintype.one_lt_card (α := R ⧸ I))
    have c : Nat.card A = Nat.card B := card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_fintype (Module.finBasis (R ⧸ I) A),
      Module.card_fintype (Module.finBasis (R ⧸ I) B),
      Fintype.card_fin, Fintype.card_fin] at c
    exact c
  let e := LinearEquiv.ofFinrankEq A B h
  letI : LinearMap.CompatibleSMul A B R (R ⧸ I) :=
    ⟨fun f r x => f.map_smul (Ideal.Quotient.mk I r) x⟩
  exact ⟨e.restrictScalars R⟩


end Selmer.ResidualSplitting

#print axioms Selmer.ResidualSplitting.sections_exist
#print axioms Selmer.ResidualSplitting.lowDegrees
#print axioms Selmer.ResidualSplitting.Classes.equiv
#print axioms Selmer.ResidualSplitting.exists_classes
#print axioms Selmer.ResidualSplitting.exists_lowDegrees
#print axioms Selmer.ResidualSplitting.rank_of_card

