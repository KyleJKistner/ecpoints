import Selmer.GroupLaw
import Selmer.Sampling

/-!
# Conjugacy classes in the one-scalar compositum

The small group G restricts onto M and maps to a commutative group R.
The pair of restrictions determines an element of G. A class label on M
together with the scalar therefore determines a conjugacy class in G.
The large group H only needs to surject onto G to compare their uniform
laws. In particular neither product map is assumed surjective.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.Atoms
open scoped Classical
open Fintype (card)
open Sampling (atom)

variable {H G M R A C : Type*} [Group G]

/-- Labels may include unused values. On the group itself they
distinguish exactly the conjugacy classes. -/
def ClassLabel (cl : G → A) : Prop :=
  ∀ g h : G, cl g = cl h ↔ ∃ x : G, x * g * x⁻¹ = h

theorem classLabel_of_separates (cl : G → A)
    (invariant : ∀ x g, cl (x * g * x⁻¹) = cl g)
    (separates : ∀ g h, cl g = cl h → ∃ x : G, x * g * x⁻¹ = h) :
    ClassLabel cl := by
  intro g h
  refine ⟨separates g h, ?_⟩
  rintro ⟨x,rfl⟩
  exact (invariant x g).symm

section Scalar
variable [Group M] [CommGroup R] (π : G →* M) (ρ : G →* R) (cl : M → A)

/-- Lift a conjugator through π. The scalar survives conjugation,
so joint injectivity upgrades the two equalities to equality in G. -/
theorem class_scalar_iff (onto : Function.Surjective π)
    (joint : Function.Injective (π.prod ρ)) (classes : ClassLabel cl)
    (g h : G) :
    (cl (π g), ρ g) = (cl (π h), ρ h) ↔ ∃ x : G, x * g * x⁻¹ = h := by
  have scalar (x y : G) : ρ (x * y * x⁻¹) = ρ y := by
    rw [map_mul, map_mul, map_inv, mul_comm (ρ x), mul_assoc, mul_inv_cancel, mul_one]
  constructor
  · intro e
    obtain ⟨hc,hr⟩ := Prod.mk.inj e
    obtain ⟨m,hm⟩ := (classes _ _).mp hc
    obtain ⟨x,hx⟩ := onto m
    refine ⟨x, joint (Prod.ext ?_ ?_)⟩
    · change π (x * g * x⁻¹) = π h
      rw [map_mul, map_mul, map_inv, hx, hm]
    · exact (scalar x g).trans hr
  · rintro ⟨x,rfl⟩
    refine Prod.ext ((classes _ _).mpr ⟨π x,?_⟩) (scalar x g).symm
    rw [map_mul, map_mul, map_inv]

/-- A change of scalar notation, for instance from the multiplicative
group wrapper to the underlying additive residue ring. -/
theorem class_scalar_read (onto : Function.Surjective π)
    (joint : Function.Injective (π.prod ρ)) (classes : ClassLabel cl)
    (read : R → C) (inj : Function.Injective read) :
    ClassLabel (fun g => (cl (π g), read (ρ g))) := by
  intro g h
  rw [← class_scalar_iff π ρ cl onto joint classes g h]
  simp only [Prod.mk.injEq, inj.eq_iff]

theorem degree_bound [Fintype G] [Fintype M] [Fintype R]
    (joint : Function.Injective (π.prod ρ)) :
    card G ≤ card M * card R := by
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective _ joint

end Scalar

/-- Every nonempty label fiber consists of one entire class. -/
theorem empty_or_class (q : G → C) (classes : ClassLabel q) (c : C) :
    (∀ h : G, q h ≠ c) ∨
      ∃ g : G, q g = c ∧ ∀ h : G, q h = c ↔ ∃ x : G, x * g * x⁻¹ = h := by
  by_cases hc : ∃ g, q g = c
  · obtain ⟨g,rfl⟩ := hc
    exact Or.inr ⟨g,rfl,fun h => eq_comm.trans (classes g h)⟩
  · exact Or.inl (fun h e => hc ⟨h,e⟩)

section Pullback
variable [Group H] [Fintype H] [Fintype G] (τ : H →* G)

/-- All counts grow by the size of the kernel on passing from the
small group G to the full compositum group H. -/
theorem count_pullback (onto : Function.Surjective τ) (P : G → Prop) :
    card {h : H // P (τ h)} = card {g : G // P g} * card {h : H // τ h = 1} := by
  let s : {h : H // P (τ h)} → {g : G // P g} := fun h => ⟨τ h.val, h.property⟩
  have fiber (g : {g : G // P g}) :
      card {h // s h = g} = card {h : H // τ h = 1} := by
    let e : {h // s h = g} ≃ {h : H // τ h = g.val} :=
      { toFun := fun h => ⟨h.val.val, congrArg Subtype.val h.property⟩
        invFun := fun h => ⟨⟨h.val, h.property.symm ▸ g.property⟩, Subtype.ext h.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Fintype.card_congr e).trans (le_antisymm
      (GroupLaw.fiber_le τ _ _ (onto _)) (GroupLaw.fiber_le τ _ _ (onto _)))
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv s), Fintype.card_sigma]
  simp only [fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem atom_card {X : Type*} [Fintype X] (q : X → C) (c : C) :
    atom (fun _ : X => 1 / (card X : ℚ)) q c =
      (card {x : X // q x = c} : ℚ) / card X := by
  simp [atom, ← Finset.sum_filter, Fintype.card_subtype, div_eq_mul_inv]

/-- Equality of uniform atom probabilities, including unused labels. -/
theorem atom_pushforward (onto : Function.Surjective τ) (q : G → C) (c : C) :
    atom (fun _ : H => 1 / (card H : ℚ)) (fun h => q (τ h)) c =
      atom (fun _ : G => 1 / (card G : ℚ)) q c := by
  have hk : 0 < card {h : H // τ h = 1} :=
    Fintype.card_pos_iff.mpr ⟨⟨1,map_one τ⟩⟩
  rw [atom_card, atom_card, count_pullback τ onto (fun g => q g = c),
    GroupLaw.uniform_vector τ 1 onto, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hk.ne')]

/-- The empirical mass of a nonempty label is exactly the sum of
weights with small-group restriction in the indicated class. -/
theorem class_sum (q : G → C) (classes : ClassLabel q) (μ : H → ℚ) (g : G) :
    atom μ (fun h => q (τ h)) (q g) =
      ∑ h : H, if ∃ x : G, x * g * x⁻¹ = τ h then μ h else 0 := by
  apply Finset.sum_congr rfl
  intro h _
  rw [show q (τ h) = q g ↔ ∃ x : G, x * g * x⁻¹ = τ h from
    eq_comm.trans (classes g (τ h))]
  split_ifs <;> rfl

/-- Exact group mean of a single conjugacy class, with normalization
by the order of the small group. -/
theorem class_probability (onto : Function.Surjective τ)
    (q : G → C) (classes : ClassLabel q) (g : G) :
    atom (fun _ : H => 1 / (card H : ℚ)) (fun h => q (τ h)) (q g) =
      (card {y : G // ∃ x : G, x * g * x⁻¹ = y} : ℚ) / card G := by
  rw [atom_pushforward τ onto, atom_card]
  have h : card {y : G // q y = q g} = card {y : G // ∃ x : G, x * g * x⁻¹ = y} :=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl G)
      (fun y => eq_comm.trans (classes g y)))
  rw [h]

/-- Unconditional class estimates in the small group supply the
atom estimates of the finite sampling theorem. Nonrealizable pairs
contribute zero on both sides, with no degree factor lost. -/
theorem atom_estimate (onto : Function.Surjective τ) (q : G → C)
    (classes : ClassLabel q) (μ : H → ℚ) {e : ℚ}
    (bound : ∀ g : G,
      |(∑ h : H, if ∃ x : G, x * g * x⁻¹ = τ h then μ h else 0) -
        (card {y : G // ∃ x : G, x * g * x⁻¹ = y} : ℚ) / card G| ≤ e)
    (c : C) :
    |atom μ (fun h => q (τ h)) c -
      atom (fun _ : H => 1 / (card H : ℚ)) (fun h => q (τ h)) c| ≤ e := by
  rcases empty_or_class q classes c with hc | ⟨g,rfl,_⟩
  · have he := (abs_nonneg _).trans (bound 1)
    simpa only [atom, if_neg (hc _), Finset.sum_const_zero, sub_zero, abs_zero] using he
  · rw [class_sum τ q classes, class_probability τ onto q classes]
    exact bound g

/-- Transfer the raw endpoint estimates themselves. The zero counts
for an unused label meet the same budgets, whose nonnegativity follows
by considering the identity class. -/
theorem atom_endpoints (onto : Function.Surjective τ) (q : G → C)
    (classes : ClassLabel q) (μ : H → ℚ) {hi lo upper lower loss : ℚ}
    (bound : ∀ g : G, Sampling.Endpoints
      (∑ h : H, if ∃ x : G, x * g * x⁻¹ = τ h then μ h else 0)
      ((card {y : G // ∃ x : G, x * g * x⁻¹ = y} : ℚ) / card G)
      hi lo upper lower loss)
    (c : C) :
    Sampling.Endpoints (atom μ (fun h => q (τ h)) c)
      (atom (fun _ : H => 1 / (card H : ℚ)) (fun h => q (τ h)) c)
      hi lo upper lower loss := by
  rcases empty_or_class q classes c with hc | ⟨g,rfl,_⟩
  · obtain ⟨hp,a,b,ha,hb,hl⟩ := bound 1
    simp only [atom, if_neg (hc _), Finset.sum_const_zero]
    refine ⟨hp, 0, 0, ?_⟩
    simp only [mul_zero, sub_zero, abs_zero]
    exact ⟨(abs_nonneg _).trans ha, (abs_nonneg _).trans hb, (abs_nonneg _).trans hl⟩
  · rw [class_sum τ q classes, class_probability τ onto q classes]
    exact bound g

end Pullback

end Selmer.Atoms

#print axioms Selmer.Atoms.class_scalar_iff
#print axioms Selmer.Atoms.class_scalar_read
#print axioms Selmer.Atoms.degree_bound
#print axioms Selmer.Atoms.empty_or_class
#print axioms Selmer.Atoms.count_pullback
#print axioms Selmer.Atoms.atom_pushforward
#print axioms Selmer.Atoms.class_probability
#print axioms Selmer.Atoms.atom_estimate
#print axioms Selmer.Atoms.atom_endpoints
