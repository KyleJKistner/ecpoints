import Bridge.ProcyclicPowerAmbiguity
import Mathlib.RingTheory.Ideal.Quotient.Index

/-!
# The residue dimensions in the abstract two-action example

Only module theory is used. The quotient is literally by (π,p), and
the result applies to any compatible vector-space instance on it.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 630000

namespace ECPoints.Coef.Ambiguity
open scoped Pointwise

variable {p n : ℕ} [Fact p.Prime] (K : Model p n)
local notation "J" => K.A
variable (V : Type) [AddCommGroup V] [L : Module K.A V]

def spanTop : Submodule J V :=
  Ideal.span ({K.C.π,(p : J)} : Set J) • (⊤ : Submodule J V)

theorem span_eq : (spanTop K V).toAddSubgroup = multiples K V := by
  have hd : K.C.π ∣ (p : J) :=
    (K.C.kernel _).mp (by rw [map_natCast,ZMod.natCast_self])
  have hI : Ideal.span ({K.C.π,(p : J)} : Set J) =
      Ideal.span ({K.C.π} : Set J) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro x (hx|hx)
      · exact hx.symm ▸ Ideal.subset_span (Set.mem_singleton K.C.π)
      · exact (Set.mem_singleton_iff.mp hx).symm ▸ Ideal.mem_span_singleton.mpr hd
    · exact Ideal.span_mono (by simp)
  unfold spanTop
  rw [hI,Submodule.ideal_span_singleton_smul]
  ext x
  change x ∈ K.C.π • (⊤ : Submodule J V) ↔ ∃ y : V, K.C.π • y = x
  simp [Submodule.mem_smul_pointwise_iff_exists]


lemma quotient_card : Nat.card (V ⧸ spanTop K V) = size K V L := by
  change Nat.card (V ⧸ (spanTop K V).toAddSubgroup) = _
  rw [span_eq]
  rfl

theorem quotient_rank (d : ℕ) (h : size K V L = p ^ d)
    (Z : Module (ZMod p) (V ⧸ spanTop K V)) :
    letI := Z
    Module.finrank (ZMod p) (V ⧸ spanTop K V) = d := by
  let := Z
  have hp : Nat.Prime p := Fact.out
  have hd := (quotient_card K V).trans h
  have : Finite (V ⧸ spanTop K V) :=
    Nat.finite_of_card_ne_zero (hd.trans_ne (pow_ne_zero _ hp.ne_zero))
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card] at hd
  exact Nat.pow_right_injective hp.one_lt hd

@[instance_reducible] def residueModule : Module (ZMod p) (V ⧸ spanTop K V) :=
  AddCommGroup.zmodModule fun z => by
    induction z using Submodule.Quotient.induction_on with
    | _ x =>
      change Submodule.Quotient.mk (p • x) = 0
      rw [Submodule.Quotient.mk_eq_zero,← Nat.cast_smul_eq_nsmul K.A]
      exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) Submodule.mem_top

def rank (P : Module J V) :=
  letI := P
  letI := residueModule K V
  Module.finrank (ZMod p) (V ⧸ spanTop K V)


lemma rank_of_card (d : ℕ) (h : size K V L = p ^ d) :
    rank K V L = d :=
  quotient_rank K V d h (residueModule K V)

lemma card_pow_rank (fin : Finite (V ⧸ multiples K V)) :
    size K V L = p ^ rank K V L := by
  let := residueModule K V
  have pos : 0 < size K V L := Nat.card_pos
  have : Finite (V ⧸ spanTop K V) :=
    Nat.finite_of_card_ne_zero ((quotient_card K V).trans_ne pos.ne')
  rw [← quotient_card,Module.natCard_eq_pow_finrank (K := ZMod p),
    Nat.card_eq_fintype_card,ZMod.card]
  rfl

variable (p) (k : ℕ)

omit L in
theorem standard_dimensions (odd : 3 ≤ p) :
    let B := standard p k
    let U := ZMod p × ZMod p
    ∃ P Q : Module B.A U, rank B U P = 1 ∧ rank B U Q = 2 ∧ Different B P Q := by
  obtain ⟨P,Q,hP,hQ,ne⟩ := standard_pair p k odd
  exact ⟨P,Q,@rank_of_card p _ _ (standard p k) _ _ P 1 (hP.trans (pow_one p).symm),
    @rank_of_card p _ _ (standard p k) _ _ Q 2 hQ,ne⟩


omit L in
theorem standard_dimensions_summand [U : Module (standard p k).A V]
    {W : Type} [AddCommGroup W] (odd : 3 ≤ p) (e : W ≃+ (V × (ZMod p × ZMod p)))
    (fin : Finite (V ⧸ multiples (standard p k) V)) :
    let B := standard p k
    ∃ P Q : Module B.A W, rank B W P = rank B V U + 1 ∧
      rank B W Q = rank B V U + 2 ∧ Different B P Q := by
  obtain ⟨P,Q,hP,hQ,ne⟩ := standard_summand p k odd e fin
  have hr := card_pow_rank (standard p k) V fin
  refine ⟨P,Q,@rank_of_card p _ _ (standard p k) W _ P _ ?_,
    @rank_of_card p _ _ (standard p k) W _ Q _ ?_,ne⟩
  · rw [hP,hr]
    exact (pow_succ _ _).symm
  · rw [hQ,hr]
    exact (pow_add _ _ _).symm


theorem finite_residue [Module.Finite K.A V] : Finite (V ⧸ multiples K V) := by
  let I := Ideal.span ({K.C.π ^ 1} : Set J)
  have : Finite (K.A ⧸ I) := inferInstanceAs (Finite (K.C.R 1))
  have e : (I • (⊤ : Submodule J V)).toAddSubgroup = multiples K V := by
    dsimp only [I]
    rw [pow_one,Submodule.ideal_span_singleton_smul]
    ext x
    change x ∈ K.C.π • (⊤ : Submodule J V) ↔ ∃ y : V, K.C.π • y = x
    simp [Submodule.mem_smul_pointwise_iff_exists]
  rw [← e]
  exact Submodule.finite_quotient_smul I (Module.Finite.fg_top (R := K.A) (M := V))

omit L in
theorem standard_dimensions_finite [U : Module (standard p k).A V]
    [Module.Finite (standard p k).A V] {W : Type} [AddCommGroup W]
    (odd : 3 ≤ p) (e : W ≃+ (V × (ZMod p × ZMod p))) :
    let B := standard p k
    ∃ P Q : Module B.A W, rank B W P = rank B V U + 1 ∧
      rank B W Q = rank B V U + 2 ∧ Different B P Q :=
  standard_dimensions_summand p V k odd e (finite_residue p (standard p k) V)

end ECPoints.Coef.Ambiguity

#print axioms ECPoints.Coef.Ambiguity.span_eq
#print axioms ECPoints.Coef.Ambiguity.quotient_rank
#print axioms ECPoints.Coef.Ambiguity.standard_dimensions
#print axioms ECPoints.Coef.Ambiguity.standard_dimensions_summand

#print axioms ECPoints.Coef.Ambiguity.standard_dimensions_finite
