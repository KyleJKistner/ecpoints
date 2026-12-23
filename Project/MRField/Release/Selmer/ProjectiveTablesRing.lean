import MRField.Release.Selmer.ProjectiveTables

/-!
# Residue and nilpotence for the dual-number coefficient ring

The residue map is the old one applied to the constant coordinate.
The vanishing exponent increases by at most one. A field section
gives both a section of the new residue map and the scalar one-half.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ProjectiveTables.JetRing
open DualNumber TrivSqZeroExt
open scoped Selmer.Pairing

variable {k R : Type*} [Field k] [CommRing R] {ρ : R →+* k}

def residue (ρ : R →+* k) : R[ε] →+* k :=
  ρ.comp (TrivSqZeroExt.fstHom R R R).toRingHom

@[simp] theorem residue_apply (ρ : R →+* k) (x : R[ε]) : residue ρ x = ρ x.fst := rfl

abbrev m (ρ : R →+* k) : Ideal R[ε] := RingHom.ker (residue ρ)

theorem mem (ρ : R →+* k) (x : R[ε]) :
    x ∈ m ρ ↔ x.fst ∈ RingHom.ker ρ := Iff.rfl

theorem split_residue [Algebra k R] (split : ∀ a, ρ (algebraMap k R a) = a) (a : k) :
    residue ρ (algebraMap k R[ε] a) = a := split a

theorem surjective [Algebra k R] (split : ∀ a, ρ (algebraMap k R a) = a) :
    Function.Surjective (residue ρ) :=
  fun a => ⟨algebraMap k R[ε] a,split_residue split a⟩

theorem maximal [Algebra k R] (split : ∀ a, ρ (algebraMap k R a) = a) :
    (m ρ).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (residue ρ) (surjective split)

theorem fix [StarRing R] (h : ∀ r, ρ (star r) = ρ r) (x : R[ε]) :
    Ideal.Quotient.mk (m ρ) (star x) = Ideal.Quotient.mk (m ρ) x := by
  rw [Ideal.Quotient.eq,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact h x.fst

def half (k R : Type*) [Field k] [CommRing R] [Algebra k R] : R[ε] :=
  algebraMap k R[ε] (2 : k)⁻¹

theorem half_spec (R : Type*) [CommRing R] [Algebra k R] (h2 : (2 : k) ≠ 0) :
    half k R + half k R = 1 := by
  rw [half,← map_add,← two_mul,mul_inv_cancel₀ h2,map_one]

theorem finite (R : Type*) [CommRing R] [Finite R] : Finite R[ε] :=
  Finite.of_injective (fun x : R[ε] => (x.fst,x.snd)) fun _ _ e =>
    TrivSqZeroExt.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem finite_dim (k R : Type*) [Field k] [CommRing R] [Algebra k R] [Finite R] :
    FiniteDimensional k R[ε] :=
  TraceExtension.dual_finite k R

theorem coordinates {n : ℕ} {x : R[ε]} (hx : x ∈ m ρ ^ (n+1)) :
    x.fst ∈ RingHom.ker ρ ^ (n+1) ∧ x.snd ∈ RingHom.ker ρ ^ n := by
  induction n generalizing x with
  | zero =>
    rw [Nat.zero_add,pow_one (m ρ)] at hx
    rw [Nat.zero_add, pow_one, pow_zero, Ideal.one_eq_top]
    exact ⟨(mem ρ x).mp hx,Submodule.mem_top⟩
  | succ n ih =>
    let I := RingHom.ker ρ
    rw [pow_succ (m ρ) (n+1)] at hx
    rw [pow_succ]
    refine Submodule.mul_induction_on
      (C := fun z => z.fst ∈ I ^ (n+1) * I ∧ z.snd ∈ I ^ (n+1)) hx ?_ ?_
    · intro a ha b hb
      obtain ⟨h₁,h₂⟩ := ih ha
      have h₃ := (mem ρ b).mp hb
      rw [fst_mul,DualNumber.snd_mul]
      refine ⟨Ideal.mul_mem_mul h₁ h₃, Submodule.add_mem _ ?_ ?_⟩
      · exact Ideal.mul_mem_right _ _ h₁
      · rw [pow_succ]
        exact Ideal.mul_mem_mul h₂ h₃
    · intro a b ha hb
      exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩

theorem nilpotent {n : ℕ} (h : RingHom.ker ρ ^ n = ⊥) : m ρ ^ (n+1) = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨h₁,h₂⟩ := coordinates hx
  rw [pow_succ,h,Ideal.bot_mul,Ideal.mem_bot] at h₁
  rw [h,Ideal.mem_bot] at h₂
  exact Ideal.mem_bot.mpr (TrivSqZeroExt.ext h₁ h₂)

/-- A finite local ring needs no separate nilpotence assumption. A nonzero
product of nonunits has pairwise distinct successive partial products.
The cardinality bound is intentionally coarse. -/
theorem ker_nilpotent [Finite R] (units : ∀ a, ρ a ≠ 0 → IsUnit a) :
    RingHom.ker ρ ^ Nat.card R = ⊥ := by
  classical
  letI := Fintype.ofFinite R
  let I := RingHom.ker ρ
  have avoid (s : Finset R) (x : R) (hx : x ≠ 0)
      (prev : ∀ z ∈ s, ∃ a ∈ I, x = z * a) : x ∉ s := by
    intro h
    obtain ⟨a,ha,e⟩ := prev x h
    have u : IsUnit (1 - a) := units _ (by
      rw [map_sub,map_one,RingHom.mem_ker.mp ha,sub_zero]
      exact one_ne_zero)
    exact hx (u.mul_left_eq_zero.mp (by rw [mul_sub,mul_one,sub_eq_zero]; exact e))
  have aux (n : ℕ) (s : Finset R) (x : R)
      (card : Fintype.card R ≤ s.card + n)
      (prev : ∀ z ∈ s, ∃ a ∈ I, x = z * a) (y : R) (hy : y ∈ I ^ n) : x * y = 0 := by
    induction n generalizing s x y with
    | zero =>
      rw [Nat.add_zero] at card
      by_cases hx : x = 0
      · rw [hx,zero_mul]
      · have hs := Finset.eq_univ_of_card s (Nat.le_antisymm s.card_le_univ card)
        exact (avoid s x hx prev (hs.symm ▸ Finset.mem_univ x)).elim
    | succ n ih =>
      by_cases hx : x = 0
      · rw [hx,zero_mul]
      have hs : Fintype.card R ≤ (insert x s).card + n := by
        rw [Finset.card_insert_of_notMem (avoid s x hx prev), Nat.add_assoc,
          Nat.add_comm 1 n]
        exact card
      rw [pow_succ'] at hy
      refine Submodule.mul_induction_on (C := fun y => x * y = 0) hy ?_ ?_
      · intro a ha b hb
        rw [← mul_assoc]
        refine ih (insert x s) (x*a) hs ?_ b hb
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨a,ha,rfl⟩
        · obtain ⟨r,hr,he⟩ := prev z hz
          exact ⟨r*a,Ideal.mul_mem_right a I hr,by rw [he,mul_assoc]⟩
      · intro a b ha hb
        rw [mul_add,ha,hb,add_zero]
  apply bot_unique
  intro y hy
  have h := aux (Nat.card R) ∅ 1 (by simp [Nat.card_eq_fintype_card]) (by simp) y hy
  exact Ideal.mem_bot.mpr ((one_mul y).symm.trans h)

theorem nilpotent_of_units [Finite R] (units : ∀ a, ρ a ≠ 0 → IsUnit a) :
    m ρ ^ (Nat.card R + 1) = ⊥ :=
  nilpotent (ker_nilpotent units)

/-- The argument applied to an algebra homomorphism. -/
theorem maximal_alg [Algebra k R] (π : R →ₐ[k] k) : (m π.toRingHom).IsMaximal :=
  maximal (ρ := π.toRingHom) π.commutes

/-- If the involution fixes the coefficient field, its action on the
residue field is forced by nilpotence. -/
theorem residue_star [StarRing R] [Algebra k R] (π : R →ₐ[k] k)
    {n : ℕ} (h : RingHom.ker π ^ n = ⊥)
    (fixed : ∀ a, star (algebraMap k R a) = algebraMap k R a) (x : R) :
    π (star x) = π x := by
  let y := algebraMap k R (π x)
  have hy : π y = π x := π.commutes _
  have e : x - y ∈ RingHom.ker π := RingHom.mem_ker.mpr (by rw [map_sub,hy,sub_self])
  have he := Ideal.pow_mem_pow e n
  rw [h,Ideal.mem_bot] at he
  have hzero : π (star (x-y)) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := n)
    rw [← map_pow,← star_pow,he,star_zero,map_zero]
  rw [star_sub, show star y = y from fixed _, map_sub, hy, sub_eq_zero] at hzero
  exact hzero

end Selmer.ProjectiveTables.JetRing

#print axioms Selmer.ProjectiveTables.JetRing.maximal
#print axioms Selmer.ProjectiveTables.JetRing.nilpotent
#print axioms Selmer.ProjectiveTables.JetRing.nilpotent_of_units
#print axioms Selmer.ProjectiveTables.JetRing.fix
#print axioms Selmer.ProjectiveTables.JetRing.half_spec
#print axioms Selmer.ProjectiveTables.JetRing.finite
#print axioms Selmer.ProjectiveTables.JetRing.finite_dim
#print axioms Selmer.ProjectiveTables.JetRing.maximal_alg
#print axioms Selmer.ProjectiveTables.JetRing.residue_star
