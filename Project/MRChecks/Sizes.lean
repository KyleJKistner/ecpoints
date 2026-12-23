import MRChecks.DualCounts

/-!
# Bounds under change of lattice

For the upper bound on the cumulative length, A is the Selmer group of
the line H_n, B the old finite Selmer group, C the new finite Selmer
group, D the cohomology of the image of the coefficient map, F the
cohomology of the new module. No surjectivity onto C is required.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Sizes
open MRChecks.Residual

variable {A B C D F : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup F]

theorem ran [Finite A] (i : A →+ B) : Nat.card i.range ≤ Nat.card A := by
  apply Nat.card_le_card_of_surjective i.rangeRestrict
  rintro ⟨y,x,rfl⟩
  exact ⟨x,rfl⟩

theorem compare [Finite A] [Finite C] [Finite D] [Finite F]
    (i : A →+ B) (g : B →+ D) (h : D →+ F) (m : C →+ F)
    (exactness : g.ker = i.range) (image : ∀ b, h (g b) ∈ m.range) :
    Nat.card B ≤ Nat.card C * Nat.card h.ker * Nat.card A := by
  let f := h.comp g.range.subtype
  have sub : f.range ≤ m.range := by
    rintro _ ⟨⟨_,b,rfl⟩,rfl⟩
    exact image b
  have ran_le : Nat.card f.range ≤ Nat.card C :=
    (Nat.card_mono (Set.toFinite (m.range : Set F)) sub).trans (ran m)
  let j : f.ker → h.ker := fun x => ⟨x.val.val,x.property⟩
  have ker_le : Nat.card f.ker ≤ Nat.card h.ker :=
    Nat.card_le_card_of_injective j (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : h.ker => x.val) e)))
  rw [count_map g, exactness, count_map f]
  exact Nat.mul_le_mul (Nat.mul_le_mul ran_le ker_le) (ran i)

/-- The bounds on kernel orders come from the cohomology sequences. -/
theorem small_kernel [Finite B] (i : A →+ B) {K : ℕ} (h : Nat.card i.ker ≤ K) :
    Nat.card A ≤ Nat.card B * K := by
  have le := Nat.card_le_card_of_injective (fun x : i.range => x.val) Subtype.val_injective
  rw [count_map i]
  exact Nat.mul_le_mul le h

theorem length_bound {p z s c r u : ℕ} (hp : 1 < p)
    (h : p^z ≤ p^s * p^c * p^r * p^u) : z ≤ s+c+r+u :=
  (Nat.pow_le_pow_iff_right hp).mp (by simpa only [pow_add] using h)

/-- The contribution of both the new lattice and its dual has to be
controlled. Bounded additive terms may depend on all the fixed data. -/
theorem interval {L U V R x k y : ℕ}
    (old : k ≤ x + R) (new : x ≤ k + U + R)
    (dual : y ≤ V + R) (gw₁ : k ≤ L + y + R) (gw₂ : L + y ≤ k + R) :
    x ≤ L + (U + V + 3 * R) ∧ L ≤ x + (U + V + 3 * R) := by
  omega

end MRChecks.Sizes
#print axioms MRChecks.Sizes.compare
