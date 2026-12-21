import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators

/-!
# Conditional group laws for sampling marked primes

The two restriction maps are r to the test group and κ to the group of
evaluation vectors (written multiplicatively). W is any width condition
on the test group. Neither disjointness of fields nor independence of
the vector coordinates is required. The inputs identifying the groups,
proving their degree bounds and comparing group and prime averages
belong to the arithmetic and analytic parts of the argument.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.GroupLaw
open scoped Classical
open Fintype (card)

variable {G M A : Type*} [Group G] [Group M] [Group A]
  (r : G →* M) (κ : G →* A) (a : A) (W : M → Prop)

/-- Elements satisfying the prescribed vector and width condition. -/
abbrev Sample := {g : G // κ g = a ∧ W (r g)}

/-- The possible projected elements, each counted once. -/
abbrev Support := {m : M // (∃ g : G, κ g = a ∧ r g = m) ∧ W m}

/-- Common kernel of the two restrictions. -/
abbrev Kernel := {g : G // κ g = 1 ∧ r g = 1}

/-- With one lift chosen, the projected support is an explicit coset
intersected with the width condition. -/
theorem support_coset (x : G) (hx : κ x = a) (m : M) :
    ((∃ g : G, κ g = a ∧ r g = m) ∧ W m) ↔
      (r x)⁻¹ * m ∈ κ.ker.map r ∧ W m := by
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact Subgroup.mem_map.mpr ⟨x⁻¹ * g, MonoidHom.mem_ker.mpr
      (by rw [map_mul, map_inv, hx, hg, inv_mul_cancel]), by rw [map_mul, map_inv]⟩
  · intro h
    obtain ⟨u, hu, hr⟩ := Subgroup.mem_map.mp h
    exact ⟨x * u, by rw [map_mul, hx, MonoidHom.mem_ker.mp hu, mul_one],
      by rw [map_mul, hr, mul_inv_cancel_left]⟩

private def lift (m : Support r κ a W) : G := m.property.1.choose

private theorem lift_spec (m : Support r κ a W) :
    κ (lift r κ a W m) = a ∧ r (lift r κ a W m) = m.val :=
  m.property.1.choose_spec

/-- Each projected element has exactly the same multiplicity. -/
def product : Support r κ a W × Kernel r κ ≃ Sample r κ a W := by
  let f : Support r κ a W × Kernel r κ → Sample r κ a W :=
    fun z => ⟨lift r κ a W z.1 * z.2.val, by
      rw [map_mul, map_mul, (lift_spec r κ a W z.1).1, (lift_spec r κ a W z.1).2,
        z.2.property.1, z.2.property.2, mul_one, mul_one]
      exact ⟨rfl, z.1.property.2⟩⟩
  have proj (z : Support r κ a W × Kernel r κ) : r (f z).val = z.1.val := by
    change r (lift r κ a W z.1 * z.2.val) = _
    rw [map_mul, (lift_spec r κ a W z.1).2, z.2.property.2, mul_one]
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨m,u⟩ ⟨n,v⟩ h
    have hm : m = n :=
      Subtype.ext ((proj (m,u)).symm.trans ((congrArg (fun g => r g.val) h).trans (proj (n,v))))
    subst n
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel (a := lift r κ a W m)
      (congrArg Subtype.val h)))
  · intro g
    let m : Support r κ a W := ⟨r g.val, ⟨g.val, g.property.1, rfl⟩, g.property.2⟩
    let u : Kernel r κ := ⟨(lift r κ a W m)⁻¹ * g.val, by
      rw [map_mul, map_mul, map_inv, map_inv, (lift_spec r κ a W m).1,
        (lift_spec r κ a W m).2, g.property.1, inv_mul_cancel]
      exact ⟨rfl, inv_mul_cancel _⟩⟩
    exact ⟨(m,u), Subtype.ext (mul_inv_cancel_left _ _)⟩

theorem product_projects (z : Support r κ a W × Kernel r κ) :
    r (product r κ a W z).val = z.1.val := by
  change r (lift r κ a W z.1 * z.2.val) = _
  rw [map_mul, (lift_spec r κ a W z.1).2, z.2.property.2, mul_one]

/-- Cross-multiplied lower bounds on counts give lower bounds on
probabilities in the uniform law. -/
theorem probability_of_count {n d L : ℕ} (pos : 0 < d) (bound : d ≤ L * n) :
    1 / (L : ℚ) ≤ (n : ℚ) / d := by
  have hL : 0 < L := Nat.pos_of_mul_pos_right (pos.trans_le bound)
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hL) (Nat.cast_pos.mpr pos)).mpr
  rw [one_mul, mul_comm, ← Nat.cast_mul]
  exact Nat.cast_le.mpr bound

section Projection
variable [Fintype G] [Fintype M]

theorem count :
    card (Sample r κ a W) = card (Support r κ a W) * card (Kernel r κ) := by
  rw [← Fintype.card_congr (product r κ a W), Fintype.card_prod]

/-- The pushforward of counting measure, for arbitrary test functions. -/
theorem sum_projection {R : Type*} [AddCommMonoid R] (f : M → R) :
    ∑ g : Sample r κ a W, f (r g.val) =
      card (Kernel r κ) • ∑ m : Support r κ a W, f m.val := by
  have h := Fintype.sum_equiv (product r κ a W) (fun z => f z.1.val)
    (fun g => f (r g.val)) (fun z => congrArg f (product_projects r κ a W z).symm)
  rw [← h, Fintype.sum_prod_type, Finset.smul_sum]
  simp only [Finset.sum_const, Finset.card_univ]

/-- Exact equality of conditional means for tests in any field of
characteristic zero, including all rational indicator tests. -/
theorem uniform_projection {R : Type*} [Field R] [CharZero R] (f : M → R) :
    (∑ g : Sample r κ a W, f (r g.val)) / card (Sample r κ a W) =
      (∑ m : Support r κ a W, f m.val) / card (Support r κ a W) := by
  have hk : 0 < card (Kernel r κ) :=
    Fintype.card_pos_iff.mpr ⟨⟨1, map_one _, map_one _⟩⟩
  rw [sum_projection, nsmul_eq_mul, count, Nat.cast_mul, mul_comm (card (Support r κ a W) : R),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk.ne')]

/-- Every possible event has group mass at least 1/D. The conclusion
includes all conjugacy-invariant events and needs no invariance. -/
theorem event_count (E : M → Prop) {D : ℕ} (degree : card M ≤ D)
    (possible : ∃ g : G, κ g = a ∧ W (r g) ∧ E (r g)) :
    card (Sample r κ a W) ≤ D * card (Sample r κ a (fun m => W m ∧ E m)) := by
  obtain ⟨g,hg,hw,he⟩ := possible
  have hp : 0 < card (Support r κ a (fun m => W m ∧ E m)) :=
    Fintype.card_pos_iff.mpr ⟨⟨r g, ⟨g,hg,rfl⟩, hw, he⟩⟩
  rw [count, ← Fintype.card_congr (product r κ a (fun m => W m ∧ E m)),
    Fintype.card_prod, ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  exact (Fintype.card_subtype_le _).trans (degree.trans (Nat.le_mul_of_pos_right D hp))

theorem event_probability (E : M → Prop) {D : ℕ} (degree : card M ≤ D)
    (possible : ∃ g : G, κ g = a ∧ W (r g) ∧ E (r g)) :
    1 / (D : ℚ) ≤
      (card {g : G // κ g = a ∧ W (r g) ∧ E (r g)} : ℚ) / card (Sample r κ a W) := by
  apply probability_of_count _ (event_count r κ a W E degree possible)
  obtain ⟨g,hg,hw,_⟩ := possible
  exact Fintype.card_pos_iff.mpr ⟨⟨g,hg,hw⟩⟩

end Projection

section Denominator
variable [Fintype G]

/-- An unconditional average with two indicator functions, in the
form used when taking a ratio of a numerator and a denominator. -/
theorem uniform_sum (f : G → ℚ) :
    (∑ g : G, (1 / (card G : ℚ)) *
      (if κ g = a then if W (r g) then f g else 0 else 0)) =
      (∑ g : Sample r κ a W, f g.val) / card G := by
  rw [← Finset.mul_sum, mul_comm, ← mul_div_assoc, mul_one]
  congr 1
  rw [← Fintype.sum_subtype_add_sum_subtype (fun g => κ g = a ∧ W (r g))]
  have h0 : ∀ g : {g : G // ¬(κ g = a ∧ W (r g))},
      (if κ g.val = a then if W (r g.val) then f g.val else 0 else 0) = 0 := by
    intro g
    by_cases h : κ g.val = a
    · rw [if_pos h, if_neg (fun hw => g.property ⟨h,hw⟩)]
    · rw [if_neg h]
  simp only [h0, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl ?_
  intro g _
  rw [if_pos g.property.1, if_pos g.property.2]

theorem uniform_mass :
    (∑ g : G, (1 / (card G : ℚ)) *
      (if κ g = a then if W (r g) then (1 : ℚ) else 0 else 0)) =
      (card (Sample r κ a W) : ℚ) / card G := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    uniform_sum r κ a W (fun _ => 1)

/-- Compare any fiber with a nonempty one by translation. -/
theorem fiber_le (b : A) (ha : ∃ x, κ x = a) :
    card {g : G // κ g = b} ≤ card {g : G // κ g = a} := by
  obtain ⟨x,hx⟩ := ha
  by_cases hb : ∃ y, κ y = b
  · obtain ⟨y,hy⟩ := hb
    let f : {g : G // κ g = b} → {g : G // κ g = a} := fun g =>
      ⟨x * y⁻¹ * g.val, by rw [map_mul, map_mul, map_inv, hx, hy, g.property,
        mul_assoc, inv_mul_cancel, mul_one]⟩
    apply Fintype.card_le_of_injective f
    intro g h e
    exact Subtype.ext (mul_left_cancel (a := x * y⁻¹) (congrArg Subtype.val e))
  · haveI : IsEmpty {g : G // κ g = b} := ⟨fun g => hb ⟨g.val,g.property⟩⟩
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _

variable [Fintype A]

/-- A feasible fiber always has at least the average size, with
equality when all vectors can occur. -/
theorem fiber_degree (ha : ∃ x, κ x = a) :
    card G ≤ card A * card {g : G // κ g = a} := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv κ), Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : A, card {g : G // κ g = a} :=
      Finset.sum_le_sum (fun b _ => fiber_le κ a b ha)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem uniform_vector (onto : Function.Surjective κ) :
    card G = card A * card {g : G // κ g = a} := by
  apply le_antisymm (fiber_degree κ a (onto a))
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv κ), Fintype.card_sigma]
  calc
    _ = ∑ _ : A, card {g : G // κ g = a} := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun b _ => fiber_le κ b a (onto b))

variable [Fintype M]

/-- For a vector group of size at most B and test degree at most D,
the mass of any feasible condition is at least 1/(DB).
This holds even when the joint restriction map has a kernel. -/
theorem denominator_count {D B : ℕ} (degree : card M ≤ D) (vectors : card A ≤ B)
    (possible : ∃ g : G, κ g = a ∧ W (r g)) :
    card G ≤ D * B * card (Sample r κ a W) := by
  obtain ⟨x,hx,hw⟩ := possible
  have hf := fiber_degree (r.prod κ) (r x, a) ⟨x, Prod.ext rfl hx⟩
  rw [Fintype.card_prod] at hf
  refine hf.trans (Nat.mul_le_mul (Nat.mul_le_mul degree vectors) ?_)
  refine @Fintype.card_subtype_mono _ (fun g => (r.prod κ) g = (r x,a))
    (fun g => κ g = a ∧ W (r g)) ?_ ?_ ?_
  intro g hg
  obtain ⟨h1,h2⟩ := Prod.mk.inj (show (r g, κ g) = (r x, a) from hg)
  exact ⟨h2, h1.symm ▸ hw⟩

theorem denominator_probability {D B : ℕ} (degree : card M ≤ D) (vectors : card A ≤ B)
    (possible : ∃ g : G, κ g = a ∧ W (r g)) :
    1 / ((D : ℚ) * B) ≤ (card (Sample r κ a W) : ℚ) / card G := by
  rw [← Nat.cast_mul]
  exact probability_of_count Fintype.card_pos
    (denominator_count r κ a W degree vectors possible)

end Denominator

section Plane
variable {K : Type*} [Field K]

/-- Determinant one on the standard plane, expressed by preservation
of its alternating area form. -/
def PreservesArea (L : (K × K) ≃ₗ[K] (K × K)) : Prop :=
  ∀ v w : K × K, (L v).1 * (L w).2 - (L v).2 * (L w).1 = v.1 * w.2 - v.2 * w.1

private theorem eq_zero_of_neg {V : Type*} [AddCommGroup V] [Module K V]
    (odd : (2 : K) ≠ 0) (x : V) (h : -x = x) : x = 0 := by
  have hz : (2 : K) • x = 0 := by rw [two_smul, neg_eq_iff_add_eq_zero.mp h]
  rw [← inv_smul_smul₀ odd x, hz, smul_zero]

/-- A determinant-one action in odd characteristic cannot have both
1 and -1 as eigenvalues. First the area is forced to vanish, then the
two coordinate dependencies are incompatible with opposite signs. -/
theorem opposite_eigenvectors (odd : (2 : K) ≠ 0) (L : (K × K) ≃ₗ[K] (K × K))
    (det : PreservesArea L) (v w : K × K) (hv : L v = v) (hw : L w = -w) :
    v = 0 ∨ w = 0 := by
  have h := det v w
  rw [hv, hw, Prod.fst_neg, Prod.snd_neg, mul_neg, mul_neg, neg_sub_neg, ← neg_sub] at h
  have dep : v.1 * w.2 = v.2 * w.1 := sub_eq_zero.mp (eq_zero_of_neg odd _ h)
  by_cases hw0 : w = 0
  · exact Or.inr hw0
  left
  have aux (c d : K) (hd : c • w = d • v) : c = 0 := by
    have hL := congrArg L hd
    rw [map_smul, map_smul, hv, hw, smul_neg, ← hd] at hL
    have hz := eq_zero_of_neg odd _ hL
    apply Classical.byContradiction
    intro hc
    exact hw0 (by rw [← inv_smul_smul₀ hc w, hz, smul_zero])
  apply Prod.ext
  · apply aux v.1 w.1
    apply Prod.ext
    · exact mul_comm _ _
    · exact dep.trans (mul_comm _ _)
  · apply aux v.2 w.2
    apply Prod.ext
    · exact dep.symm.trans (mul_comm _ _)
    · exact mul_comm _ _

variable (ρ : M →* ((K × K) ≃ₗ[K] (K × K)))

/-- A lift of minus identity fixing every Kummer coordinate.
Raising any lift to the odd exponent of the vector group suffices. -/
theorem lift_minus (onto : Function.Surjective r)
    (minus : ∃ m, ∀ v, ρ m v = -v)
    {n : ℕ} (odd : Odd n) (kill : ∀ b : A, b ^ n = 1) :
    ∃ s : G, κ s = 1 ∧ ∀ v, ρ (r s) v = -v := by
  obtain ⟨m,hm⟩ := minus
  obtain ⟨x,hx⟩ := onto m
  refine ⟨x ^ n, by rw [map_pow, kill], ?_⟩
  have sqr : (ρ m) ^ 2 = 1 := by
    apply LinearEquiv.ext
    intro v
    rw [sq, LinearEquiv.mul_apply, hm, hm, neg_neg]
    rfl
  obtain ⟨k,rfl⟩ := odd
  intro v
  rw [map_pow, hx, map_pow, pow_succ, pow_mul, sqr, one_pow, one_mul, hm]

/-- Width zero is exactly absence of a nonzero fixed vector. -/
def Silent (m : M) : Prop := ∀ v, ρ m v = v → v = 0

theorem silent_or_translate (odd : (2 : K) ≠ 0) (det : ∀ m, PreservesArea (ρ m))
    (s : G) (minus : ∀ v, ρ (r s) v = -v) (g : G) :
    Silent ρ (r g) ∨ Silent ρ (r (s * g)) := by
  by_cases h : Silent ρ (r g)
  · exact Or.inl h
  right
  intro w hw
  rw [map_mul, map_mul, LinearEquiv.mul_apply, minus] at hw
  have hw' : ρ (r g) w = -w := neg_eq_iff_eq_neg.mp hw
  by_contra hn
  apply h
  intro v hv
  exact (opposite_eigenvectors odd _ (det _) v w hv hw').resolve_right hn

end Plane

section Half
variable [Fintype G]

/-- An injection of each vector fiber into two copies of its silent
subset. Translation need not itself be an involution on G. -/
theorem half_by_translation (s : G) (hs : κ s = 1)
    (cover : ∀ g : G, W (r g) ∨ W (r (s * g))) :
    card {g : G // κ g = a} ≤ 2 * card (Sample r κ a W) := by
  let P : {g : G // κ g = a} → Prop := fun g => W (r g.val)
  let f : {g // ¬ P g} → {g // P g} := fun g =>
    ⟨⟨s * g.val.val, by rw [map_mul, hs, one_mul, g.val.property]⟩,
      (cover g.val.val).resolve_left g.property⟩
  have h : card {g // ¬ P g} ≤ card {g // P g} := by
    apply Fintype.card_le_of_injective f
    intro g h e
    exact Subtype.ext (Subtype.ext (mul_left_cancel (a := s)
      (congrArg (fun z => z.val.val) e)))
  have ha : card {g // P g} = card (Sample r κ a W) :=
    Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun g => κ g = a) (fun g => W (r g)))
  have hb := Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum] at hb
  rw [← hb, ← ha, two_mul]
  exact Nat.add_le_add_left h _

variable {K : Type*} [Field K] (ρ : M →* ((K × K) ≃ₗ[K] (K × K)))

theorem silent_count (onto : Function.Surjective r)
    (minus : ∃ m, ∀ v, ρ m v = -v)
    {n : ℕ} (odd : Odd n) (kill : ∀ b : A, b ^ n = 1)
    (two : (2 : K) ≠ 0) (det : ∀ m, PreservesArea (ρ m)) :
    card {g : G // κ g = a} ≤ 2 * card (Sample r κ a (Silent ρ)) := by
  obtain ⟨s,hs,hρ⟩ := lift_minus r κ ρ onto minus odd kill
  exact half_by_translation r κ a (Silent ρ) s hs (silent_or_translate r ρ two det s hρ)

/-- Whenever W allows all silent elements, for example widths 0 or 1,
at least half the accepted elements are silent, and every feasible
vector has a nonempty accepted fiber. -/
theorem silent_probability (onto : Function.Surjective r)
    (minus : ∃ m, ∀ v, ρ m v = -v)
    {n : ℕ} (odd : Odd n) (kill : ∀ b : A, b ^ n = 1)
    (two : (2 : K) ≠ 0) (det : ∀ m, PreservesArea (ρ m))
    (accept : ∀ m, Silent ρ m → W m) (ha : ∃ g, κ g = a) :
    1 / (2 : ℚ) ≤ (card (Sample r κ a (Silent ρ)) : ℚ) / card (Sample r κ a W) := by
  have hs := silent_count r κ a ρ onto minus odd kill two det
  have h1 : card (Sample r κ a W) ≤ card {g : G // κ g = a} :=
    Fintype.card_subtype_mono _ _ (fun _ h => h.1)
  have h2 : card (Sample r κ a (Silent ρ)) ≤ card (Sample r κ a W) :=
    Fintype.card_subtype_mono _ _ (fun g h => ⟨h.1, accept (r g) h.2⟩)
  have hp : 0 < card {g : G // κ g = a} :=
    Fintype.card_pos_iff.mpr ⟨⟨ha.choose, ha.choose_spec⟩⟩
  have hu := (Nat.pos_of_mul_pos_left (hp.trans_le hs)).trans_le h2
  simpa only [Nat.cast_ofNat] using probability_of_count hu (h1.trans hs)

/-- Improved denominator bound for width sets containing zero.
For the degree-p sampling problem the vector group has order p^|B|. -/
theorem silent_denominator [Fintype A] (onto : Function.Surjective r)
    (minus : ∃ m, ∀ v, ρ m v = -v)
    {n : ℕ} (odd : Odd n) (kill : ∀ b : A, b ^ n = 1)
    (two : (2 : K) ≠ 0) (det : ∀ m, PreservesArea (ρ m))
    (accept : ∀ m, Silent ρ m → W m) (ha : ∃ g, κ g = a) :
    card G ≤ 2 * card A * card (Sample r κ a W) := by
  have hs := silent_count r κ a ρ onto minus odd kill two det
  have hw : card (Sample r κ a (Silent ρ)) ≤ card (Sample r κ a W) :=
    Fintype.card_subtype_mono _ _ (fun g h => ⟨h.1, accept (r g) h.2⟩)
  rw [Nat.mul_comm 2, Nat.mul_assoc]
  exact (fiber_degree κ a ha).trans (Nat.mul_le_mul_left _
    (hs.trans (Nat.mul_le_mul_left 2 hw)))

theorem silent_denominator_probability [Fintype A] (onto : Function.Surjective r)
    (minus : ∃ m, ∀ v, ρ m v = -v)
    {n : ℕ} (odd : Odd n) (kill : ∀ b : A, b ^ n = 1)
    (two : (2 : K) ≠ 0) (det : ∀ m, PreservesArea (ρ m))
    (accept : ∀ m, Silent ρ m → W m) (ha : ∃ g, κ g = a) :
    1 / (2 * (card A : ℚ)) ≤ (card (Sample r κ a W) : ℚ) / card G := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using probability_of_count Fintype.card_pos
    (silent_denominator r κ a W ρ onto minus odd kill two det accept ha)

end Half
end Selmer.GroupLaw

#print axioms Selmer.GroupLaw.support_coset
#print axioms Selmer.GroupLaw.product
#print axioms Selmer.GroupLaw.sum_projection
#print axioms Selmer.GroupLaw.uniform_projection
#print axioms Selmer.GroupLaw.event_probability
#print axioms Selmer.GroupLaw.uniform_mass
#print axioms Selmer.GroupLaw.uniform_vector
#print axioms Selmer.GroupLaw.denominator_probability
#print axioms Selmer.GroupLaw.opposite_eigenvectors
#print axioms Selmer.GroupLaw.lift_minus
#print axioms Selmer.GroupLaw.silent_count
#print axioms Selmer.GroupLaw.silent_probability
#print axioms Selmer.GroupLaw.silent_denominator_probability
