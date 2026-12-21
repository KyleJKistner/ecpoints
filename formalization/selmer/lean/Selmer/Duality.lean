import Selmer.Normalize

/-!
# Finite character duality for the specialized two-term complex

A character of the coefficient ring detecting every nonzero principal ideal
gives a perfect pairing of the cokernel against the kernel of a skew-Hermitian
matrix. The character target may be infinite. We use only a bound on its
finite torsion, deriving the requisite bound on character groups below.
The finite duality needs no character extension theorem and no freeness
of cohomology. Only the final passage to a quotient of the dual of the
possibly infinite ambient group assumes character extension.
-/

set_option autoImplicit false

noncomputable section

namespace Selmer.Duality

open Matrix Selmer.Normalize

variable {T : Type*} [AddCommGroup T]

/-- For each positive integer, at most that many elements are killed by it.
The finiteness clause is necessary since `Nat.card` is zero on infinite types. -/
def TorsionBound (T : Type*) [AddCommGroup T] : Prop :=
  ∀ n : ℕ, 0 < n → Finite {t : T // n • t = 0} ∧ Nat.card {t : T // n • t = 0} ≤ n

section Characters

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

private lemma card_quotient (H : AddSubgroup A) :
    Nat.card A = Nat.card H * Nat.card (A ⧸ H) :=
  Submodule.card_eq_card_quotient_mul_card H.toIntSubmodule

private lemma card_ker_range (f : A →+ B) :
    Nat.card A = Nat.card f.ker * Nat.card f.range := by
  rw [card_quotient f.ker, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

private lemma small_order [Finite A] (x : A) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Nat.card A ∧ n • x = 0 := by
  let f : Fin (Nat.card A + 1) → A := fun i => i.val • x
  have hn : ¬Function.Injective f := by
    intro hi
    have h := Nat.card_le_card_of_injective f hi
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    exact Nat.not_succ_le_self _ h
  obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hn
  have aux (a b : Fin (Nat.card A + 1)) (hlt : a < b) (h : f b = f a) :
      ∃ n : ℕ, 0 < n ∧ n ≤ Nat.card A ∧ n • x = 0 := by
    refine ⟨b.val - a.val, Nat.sub_pos_of_lt hlt,
      (Nat.sub_le _ _).trans (Nat.le_of_lt_succ b.isLt), ?_⟩
    rw [sub_nsmul x (show a.val ≤ b.val from hlt.le)]
    exact (congrArg (· + -(f a)) h).trans (add_neg_cancel _)
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux i j h he.symm
  · exact aux j i h he

private lemma eval_bound [Finite A] (hT : TorsionBound T) (x : A) :
    let e : (A →+ T) →+ T := AddMonoidHom.eval x
    Finite e.range ∧ Nat.card e.range ≤ Nat.card (AddSubgroup.zmultiples x) := by
  let H := AddSubgroup.zmultiples x
  let e : (A →+ T) →+ T := AddMonoidHom.eval x
  obtain ⟨n, hn, hle, hnx⟩ := small_order (⟨x, AddSubgroup.mem_zmultiples x⟩ : H)
  have hx : n • x = 0 := congrArg Subtype.val hnx
  obtain ⟨hf, hc⟩ := hT n hn
  let i : e.range → {t : T // n • t = 0} := fun t => ⟨t.val, by
    obtain ⟨χ, hχ⟩ := t.property
    rw [← hχ]
    change n • χ x = 0
    rw [← map_nsmul, hx, map_zero]⟩
  have hi : Function.Injective i := fun _ _ h =>
    Subtype.ext (congrArg (fun t : {u : T // n • u = 0} => t.val) h)
  exact ⟨Finite.of_injective i hi, (Nat.card_le_card_of_injective i hi).trans (hc.trans hle)⟩

/-- Induct on the order of the source. Evaluation at a nonzero element
takes at most as many values as the order of its cyclic subgroup, and
characters in the kernel factor through the strictly smaller quotient. -/
theorem character_bound (hT : TorsionBound T) (G : Type*) [AddCommGroup G] [Finite G] :
    Finite (G →+ T) ∧ Nat.card (G →+ T) ≤ Nat.card G := by
  cases subsingleton_or_nontrivial G with
  | inl hs => exact ⟨inferInstance, by rw [Nat.card_unique, Nat.card_unique]⟩
  | inr hn =>
    obtain ⟨x, hx⟩ := exists_ne (0 : G)
    let H := AddSubgroup.zmultiples x
    have hcard : 1 < Nat.card H := by
      have h₁ : Nat.card H ≠ 1 := by
        intro h
        haveI := (Nat.card_eq_one_iff_unique.mp h).1
        exact hx (congrArg Subtype.val (Subsingleton.elim
          (⟨x, AddSubgroup.mem_zmultiples x⟩ : H) 0))
      exact lt_of_le_of_ne Nat.card_pos h₁.symm
    haveI : Finite (G ⧸ H) := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective _)
    have hlt : Nat.card (G ⧸ H) < Nat.card G := by
      rw [card_quotient H]
      simpa only [one_mul] using
        Nat.mul_lt_mul_of_pos_right hcard (Nat.card_pos (α := G ⧸ H))
    obtain ⟨hf, hb⟩ := character_bound hT (G ⧸ H)
    let e : (G →+ T) →+ T := AddMonoidHom.eval x
    let k : e.ker → ((G ⧸ H) →+ T) := fun χ => QuotientAddGroup.lift H χ.val (by
      intro y hy
      obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
      have hχ : χ.val x = 0 := χ.property
      rw [AddMonoidHom.mem_ker, map_zsmul, hχ, zsmul_zero])
    have hk : Function.Injective k := by
      intro χ ψ h
      exact Subtype.ext (AddMonoidHom.ext fun y =>
        DFunLike.congr_fun h (QuotientAddGroup.mk' H y))
    haveI := Finite.of_injective k hk
    obtain ⟨he, hc⟩ := eval_bound hT x
    have hc' : Nat.card (G →+ T) = Nat.card e.ker * Nat.card e.range := card_ker_range e
    constructor
    · exact (Nat.card_pos_iff.mp (show 0 < Nat.card (G →+ T) by
        rw [hc']
        exact Nat.mul_pos Nat.card_pos Nat.card_pos)).2
    · rw [hc', card_quotient H, mul_comm (Nat.card H)]
      exact Nat.mul_le_mul ((Nat.card_le_card_of_injective k hk).trans hb) hc
termination_by Nat.card G
decreasing_by exact hlt

private lemma bijective_of_card [Finite A] [Finite B] (hT : TorsionBound T)
    (f : A →+ B →+ T) (hc : Nat.card A = Nat.card B) (hi : Function.Injective f) :
    Function.Bijective f := by
  obtain ⟨hf, hb⟩ := character_bound hT B
  exact (Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi, le_antisymm (Nat.card_le_card_of_injective _ hi) (hc ▸ hb)⟩

/-- For equally large finite groups, separation on the right suffices.
The right factor embeds in the character group of the *image* of the
left factor. Counting shows that this image has full order. -/
theorem perfect_of_injective_flip [Finite A] [Finite B] (hT : TorsionBound T)
    (f : A →+ B →+ T) (hc : Nat.card A = Nat.card B) (hi : Function.Injective f.flip) :
    Function.Bijective f ∧ Function.Bijective f.flip := by
  haveI : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  let e : B → (f.range →+ T) := fun b => (AddMonoidHom.eval b).comp f.range.subtype
  have he : Function.Injective e := by
    intro b c h
    exact hi (AddMonoidHom.ext fun a => DFunLike.congr_fun h (f.rangeRestrict a))
  obtain ⟨hf, hb⟩ := character_bound hT f.range
  have hr : Nat.card A = Nat.card f.range :=
    le_antisymm (hc.trans_le ((Nat.card_le_card_of_injective e he).trans hb))
      (Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective)
  have hinj := ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨f.rangeRestrict_surjective, hr⟩).1
  exact ⟨bijective_of_card hT f hc (fun _ _ h => hinj (Subtype.ext h)),
    bijective_of_card hT f.flip hc.symm hi⟩

end Characters

section StarDual

open scoped DomMulAct

/-- Additive characters equipped with the contragredient scalar action. -/
def StarDual (A T : Type*) [AddCommGroup A] [AddCommGroup T] := A →+ T

variable {R A B : Type*} [CommRing R] [StarRing R] [AddCommGroup A] [AddCommGroup B]

instance : AddCommGroup (StarDual A T) := inferInstanceAs (AddCommGroup (A →+ T))

instance : FunLike (StarDual A T) A T := inferInstanceAs (FunLike (A →+ T) A T)
instance : AddMonoidHomClass (StarDual A T) A T :=
  inferInstanceAs (AddMonoidHomClass (A →+ T) A T)

variable [Module R A] [Module R B]

instance : Module R (StarDual A T) :=
  Module.compHom (R := Rᵈᵐᵃ) (A →+ T)
    ((RingEquiv.toOpposite R).toRingHom.comp (starRingEnd R) : R →+* Rᵈᵐᵃ)

@[simp] lemma StarDual.smul_apply (r : R) (f : StarDual A T) (a : A) :
    (r • f) a = f (star r • a) := rfl

/-- A balanced character pairing yields a linear equivalence once it is
bijective on the first argument. -/
def starDualEquiv (f : A →+ B →+ T) (hf : Function.Bijective f)
    (hs : ∀ (r : R) a b, f (r • a) b = f a (star r • b)) : A ≃ₗ[R] StarDual B T :=
  let F : A →ₗ[R] StarDual B T :=
    { toFun := fun a => f a
      map_add' := fun a b => map_add f a b
      map_smul' := by intro r a; apply DFunLike.ext; exact hs r a }
  LinearEquiv.ofBijective F hf

end StarDual

section Matrix

variable {R ι : Type*} [CommRing R]

/-- No nonzero principal ideal of the coefficient ring lies in the kernel. -/
def Detects (χ : R →+ T) : Prop :=
  ∀ x : R, (∀ r : R, χ (x * r) = 0) → x = 0

/-- It suffices to have a socle element seen by the character that belongs
to every nonzero principal ideal, as in a truncated discrete valuation ring. -/
lemma detects_of_socle {χ : R →+ T} {s : R} (hs : χ s ≠ 0)
    (h : ∀ x : R, x ≠ 0 → x ∣ s) : Detects χ := by
  intro x hx
  by_contra hne
  obtain ⟨a, ha⟩ := h x hne
  exact hs (ha ▸ hx a)

variable [Fintype ι]

/-- Degree-one cohomology of the two-term presentation. -/
abbrev Kernel (M : Matrix ι ι R) := ↥(LinearMap.ker (differential M))

/-- The kernel and the cokernel of any endomorphism of the finite free
module have the same order, even if they are not free. -/
lemma card_coker [Finite R] (M : Matrix ι ι R) : Nat.card (Coker M) = Nat.card (Kernel M) := by
  let f := differential M
  have h : Nat.card (ι → R) = Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) :=
    card_ker_range f.toAddMonoidHom
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := LinearMap.range f))
  rw [← Submodule.card_eq_card_quotient_mul_card, h, mul_comm]

variable [StarRing R] {M : Matrix ι ι R}

/-- Every cycle annihilates the boundaries under the normalized chain pairing. -/
lemma annihilates (hM : Mᴴ = -M) (y : Kernel M) (x : ι → R) :
    star y.val ⬝ᵥ (M *ᵥ x) = 0 := by
  have hy : M *ᵥ y.val = 0 := y.property
  have h : star y.val ᵥ* M = 0 := by
    apply star_eq_zero.mp
    rw [Matrix.star_vecMul, star_star, hM, Matrix.neg_mulVec, hy, neg_zero]
  rw [Matrix.dotProduct_mulVec, h, zero_dotProduct]

/-- The normalized degree-two-against-one block, descended to cohomology. -/
def atCycle (hM : Mᴴ = -M) (y : Kernel M) : Coker M →ₗ[R] R :=
  (LinearMap.range (differential M)).liftQ
    { toFun := fun x => star y.val ⬝ᵥ x
      map_add' := dotProduct_add _
      map_smul' := fun r x => dotProduct_smul r _ x }
    (by
      rintro _ ⟨x, rfl⟩
      exact annihilates hM y x)

@[simp] lemma atCycle_mk (hM : Mᴴ = -M) (y : Kernel M) (x : ι → R) :
    atCycle hM y (Submodule.Quotient.mk x) = star y.val ⬝ᵥ x := rfl

/-- Apply the additive character after descending the pairing. -/
def pairing (hM : Mᴴ = -M) (χ : R →+ T) : Coker M →+ Kernel M →+ T :=
  AddMonoidHom.flip
    { toFun := fun y => χ.comp (atCycle hM y).toAddMonoidHom
      map_zero' := by
        apply AddMonoidHom.ext
        intro x
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change χ (star (0 : ι → R) ⬝ᵥ v) = 0
        rw [star_zero, zero_dotProduct, map_zero]
      map_add' := by
        intro y z
        apply AddMonoidHom.ext
        intro x
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change χ (star (y.val + z.val) ⬝ᵥ v) =
          χ (star y.val ⬝ᵥ v) + χ (star z.val ⬝ᵥ v)
        rw [star_add, add_dotProduct, map_add] }

@[simp] lemma pairing_mk (hM : Mᴴ = -M) (χ : R →+ T) (x : ι → R) (y : Kernel M) :
    pairing hM χ (Submodule.Quotient.mk x) y = χ (star y.val ⬝ᵥ x) := rfl

/-- Conjugate-linearity in degree one puts the involution on the
argument of a character, with no scalar action needed on its target. -/
theorem pairing_smul (hM : Mᴴ = -M) (χ : R →+ T) (r : R) (x : Coker M) (y : Kernel M) :
    pairing hM χ (r • x) y = pairing hM χ x (star r • y) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change χ (star y.val ⬝ᵥ (r • v)) = χ (star (star r • y.val) ⬝ᵥ v)
  rw [star_smul, star_star, smul_dotProduct, dotProduct_smul]

/-- Test a putative right radical vector on individual coordinates. -/
theorem pairing_injective_flip (hM : Mᴴ = -M) {χ : R →+ T} (hχ : Detects χ) :
    Function.Injective (pairing hM χ).flip := by
  classical
  rw [injective_iff_map_eq_zero]
  intro y hy
  apply Subtype.ext
  funext i
  apply star_eq_zero.mp
  apply hχ
  intro r
  have h := DFunLike.congr_fun hy (Submodule.Quotient.mk (Pi.single i r))
  rw [AddMonoidHom.flip_apply, pairing_mk, dotProduct_single, Pi.star_apply] at h
  exact h

variable [Finite R]

/-- Both maps into the full additive character group are bijections. -/
theorem perfect (hM : Mᴴ = -M) {χ : R →+ T} (hχ : Detects χ) (hT : TorsionBound T) :
    Function.Bijective (pairing hM χ) ∧ Function.Bijective (pairing hM χ).flip := by
  haveI : Finite (Coker M) := Finite.of_surjective _
    (Submodule.Quotient.mk_surjective (LinearMap.range (differential M)))
  exact perfect_of_injective_flip hT _ (card_coker M) (pairing_injective_flip hM hχ)

/-- The specialized degree-two cokernel is the contragredient dual of
degree-one cohomology as a module over the coefficient ring. -/
def cokerEquivDual (hM : Mᴴ = -M) {χ : R →+ T} (hχ : Detects χ) (hT : TorsionBound T) :
    Coker M ≃ₗ[R] StarDual (Kernel M) T :=
  starDualEquiv _ (perfect hM hχ hT).1 (pairing_smul hM χ)

@[simp] theorem cokerEquivDual_mk (hM : Mᴴ = -M) {χ : R →+ T} (hχ : Detects χ)
    (hT : TorsionBound T) (x : ι → R) (y : Kernel M) :
    cokerEquivDual hM hχ hT (Submodule.Quotient.mk x) y = χ (star y.val ⬝ᵥ x) := rfl

/-- The transpose identification is also linear for the contragredient action. -/
def kernelEquivDual (hM : Mᴴ = -M) {χ : R →+ T} (hχ : Detects χ) (hT : TorsionBound T) :
    Kernel M ≃ₗ[R] StarDual (Coker M) T :=
  starDualEquiv _ (perfect hM hχ hT).2 (by
    intro r y x
    rw [AddMonoidHom.flip_apply, AddMonoidHom.flip_apply, pairing_smul, star_star])

end Matrix

section Torsion

/-! Passing from the dual of a torsion subgroup to a quotient of the
full dual is a separate step. For this step the ambient group can be
infinite, and we isolate the extension property of the character target. -/

variable {R A : Type*} [CommRing R] [StarRing R] [AddCommGroup A] [Module R A]

/-- Every additive character of a subgroup extends to the ambient group. -/
def Extends (A T : Type*) [AddCommGroup A] [AddCommGroup T] : Prop :=
  ∀ (H : AddSubgroup A) (ψ : H →+ T), ∃ χ : A →+ T, ∀ x : H, χ x.val = ψ x

abbrev Torsion (A : Type*) [AddCommGroup A] [Module R A] (r : R) :=
  LinearMap.ker (LinearMap.lsmul R A r)

abbrev ModScalar (A : Type*) [AddCommGroup A] [Module R A] (r : R) :=
  A ⧸ LinearMap.range (LinearMap.lsmul R A r)

/-- Restriction with the contragredient action on both character modules. -/
def restrict (U : Submodule R A) : StarDual A T →ₗ[R] StarDual U T where
  toFun χ := AddMonoidHom.comp χ U.subtype.toAddMonoidHom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [StarRing R] in
private lemma smul_zero_of_dvd {r s : R} (h : r ∣ s) {x : A} (hx : r • x = 0) :
    s • x = 0 := by
  obtain ⟨a, rfl⟩ := h
  rw [mul_comm, MulAction.mul_smul, hx, smul_zero]

/-- Restriction to the torsion subgroup descends modulo the scalar
when the conjugate is a multiple of it. -/
def restrictMod {r : R} (hr : r ∣ star r) :
    ModScalar (StarDual A T) r →ₗ[R] StarDual (Torsion A r) T :=
  Submodule.liftQ _ (restrict (Torsion A r)) (by
    rintro _ ⟨χ, rfl⟩
    rw [LinearMap.mem_ker]
    apply DFunLike.ext
    intro x
    change (χ : A →+ T) (star r • x.val) = 0
    rw [smul_zero_of_dvd hr (show r • x.val = 0 from x.property), map_zero])

/-- Duality takes `r`-torsion to the quotient by `r` if the two conjugate
scalars generate the same ideal. The kernel computation factors a character
trivial on torsion through multiplication by `star r`, then extends it. -/
def dualTorsionEquiv {r : R} (hr : r ∣ star r) (hr' : star r ∣ r) (he : Extends A T) :
    ModScalar (StarDual A T) r ≃ₗ[R] StarDual (Torsion A r) T :=
  LinearEquiv.ofBijective (restrictMod hr) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x
      obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      intro hχ
      let f : A →+ A := AddMonoidHom.smul (star r)
      have hker : f.rangeRestrict.ker ≤ (χ : A →+ T).ker := by
        intro y hy
        have hy' : star r • y = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp hy)
        exact DFunLike.congr_fun hχ (⟨y, smul_zero_of_dvd hr' hy'⟩ : Torsion A r)
      let ψ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨χ, hker⟩
      obtain ⟨φ, hφ⟩ := he f.range ψ
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨φ, ?_⟩
      apply DFunLike.ext
      intro y
      change φ (f.rangeRestrict y).val = χ y
      rw [hφ]
      exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
    · intro ψ
      obtain ⟨χ, hχ⟩ := he (Torsion A r).toAddSubgroup ψ
      exact ⟨Submodule.Quotient.mk χ, DFunLike.ext _ _ hχ⟩)

@[simp] theorem dualTorsionEquiv_mk {r : R} (hr : r ∣ star r) (hr' : star r ∣ r)
    (he : Extends A T) (χ : StarDual A T) (x : Torsion A r) :
    dualTorsionEquiv hr hr' he (Submodule.Quotient.mk χ) x = χ x.val := rfl

variable {S ι : Type*} [CommRing S] [StarRing S] [Finite S] [Fintype ι]
  {M : Matrix ι ι S}

/-- Algebraic specialization in Lemma 1.3. Here `A` models the ambient
discrete group over the original ring, and `S` is the finite specialized
coefficient ring. The comparison of degree one with the torsion subgroup
and the extension property of the character target are inputs. The output
is linear over the original ring via `f`. -/
def specialization (f : R →+* S) (hstar : ∀ r, f (star r) = star (f r))
    (hM : Mᴴ = -M) {χ : S →+ T} (hχ : Detects χ) (hT : TorsionBound T)
    {π : R} (hπ : Associated (star π) π) (a : ℕ) (he : Extends A T)
    (e : Kernel M ≃+ Torsion A (π ^ a))
    (hequiv : ∀ (r : R) y, e (f r • y) = r • e y) :
    letI : Module R (Coker M) := Module.compHom (Coker M) f
    Coker M ≃ₗ[R] ModScalar (StarDual A T) (π ^ a) := by
  letI : Module R (Coker M) := Module.compHom (Coker M) f
  have h₁ : π ^ a ∣ star (π ^ a) := by
    rw [star_pow]
    exact pow_dvd_pow_of_dvd hπ.dvd_dvd.2 a
  have h₂ : star (π ^ a) ∣ π ^ a := by
    rw [star_pow]
    exact pow_dvd_pow_of_dvd hπ.dvd a
  let p := (pairing hM χ).compl₂ e.symm.toAddMonoidHom
  have hp : Function.Bijective p :=
    (e.addMonoidHomCongr (AddEquiv.refl T)).bijective.comp (perfect hM hχ hT).1
  refine (starDualEquiv p hp ?_).trans (dualTorsionEquiv h₁ h₂ he).symm
  intro r x y
  change pairing hM χ (f r • x) (e.symm y) = pairing hM χ x (e.symm (star r • y))
  rw [pairing_smul, ← hstar]
  apply congrArg (pairing hM χ x)
  apply e.injective
  rw [hequiv, e.apply_symm_apply, e.apply_symm_apply]

/-- Apply the same identification to a single matrix over the switch ring
`B` at any specialization `g` respecting the involution. -/
def specialization_map {B : Type*} [CommRing B] [StarRing B] {D : Matrix ι ι B}
    (hD : Dᴴ = -D) (g : B →+* S) (hg : ∀ b, g (star b) = star (g b))
    (f : R →+* S) (hstar : ∀ r, f (star r) = star (f r))
    {χ : S →+ T} (hχ : Detects χ) (hT : TorsionBound T)
    {π : R} (hπ : Associated (star π) π) (a : ℕ) (he : Extends A T)
    (e : Kernel (D.map g) ≃+ Torsion A (π ^ a))
    (hequiv : ∀ (r : R) y, e (f r • y) = r • e y) :
    letI : Module R (Coker (D.map g)) := Module.compHom (Coker (D.map g)) f
    Coker (D.map g) ≃ₗ[R] ModScalar (StarDual A T) (π ^ a) :=
  specialization f hstar (M := D.map g) (by
    rw [← Matrix.conjTranspose_map _ hg, hD]
    exact Matrix.ext fun i j => map_neg g (D i j)) hχ hT hπ a he e hequiv

end Torsion

end Selmer.Duality

#print axioms Selmer.Duality.character_bound
#print axioms Selmer.Duality.perfect
#print axioms Selmer.Duality.cokerEquivDual
#print axioms Selmer.Duality.kernelEquivDual
#print axioms Selmer.Duality.dualTorsionEquiv
#print axioms Selmer.Duality.specialization
#print axioms Selmer.Duality.specialization_map
