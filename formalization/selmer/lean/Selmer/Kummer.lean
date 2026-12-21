import Selmer.Probe
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# A scalar Kummer reading from the action on one radical

Take q = p^k in the application. The calculation works for any positive
q. The action on α_b gives a ratio in the q-torsion. Identifying this
torsion with ℤ/q gives a crossed homomorphism. Pointwise fixation of the
torsion makes it an ordinary homomorphism, with the codomain used in
the prime-selection model. Acting on a single product of radicals then
reads precisely one dot product.

All groups and the torsion identification are inputs. The construction
does not require independent radicals or a surjective evaluation map.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Kummer

open Multiplicative
variable {G B T : Type*} [Group G] [CommGroup T] {q : ℕ}

/-- The least nonnegative representative of a residue at positive modulus. -/
def rep {q : ℕ} [NeZero q] (x : ZMod q) : ℕ := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact (show Fin (n+1) from x).val

theorem rep_lt [NeZero q] (x : ZMod q) : rep x < q := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact (show Fin (n+1) from x).isLt

@[simp] theorem cast_rep [NeZero q] (x : ZMod q) : (rep x : ZMod q) = x := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change Fin (n+1) at x
    change (x.val : Fin (n+1)) = x
    exact Fin.ext ((Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt x.isLt))

/-- Data before imposing the trivial action on roots of unity. -/
structure Radicals (G B T : Type*) [Group G] [CommGroup T] (q : ℕ) where
  act : G →* MulAut T
  α : B → T
  base_fixed : ∀ g b, act g (α b ^ q) = α b ^ q
  μ : Multiplicative (ZMod q) →* T
  injective : Function.Injective μ
  torsion : ∀ t : T, t ^ q = 1 → ∃ z, μ z = t

namespace Radicals
variable (D : Radicals G B T q)

/-- Pointwise fixation of μ_q, as when the base field contains μ_q. -/
def Fixed : Prop := ∀ g z, D.act g (D.μ z) = D.μ z

/-- The reverse inclusion in the description of the q-torsion is automatic. -/
theorem μ_pow (z : Multiplicative (ZMod q)) : D.μ z ^ q = 1 := by
  have zero : (q : ZMod q) = 0 := by
    cases q with
    | zero => exact Nat.cast_zero
    | succ n =>
      change (↑(n+1 : ℕ) : Fin (n+1)) = 0
      rw [Fin.ext_iff, Fin.val_natCast, Nat.mod_self, Fin.val_zero]
  have hz : z ^ q = 1 := by
    apply toAdd.injective
    rw [toAdd_pow, nsmul_eq_mul, zero, zero_mul, toAdd_one]
  rw [← map_pow, hz, map_one]

theorem fixed_iff : D.Fixed ↔ ∀ g t, t ^ q = 1 → D.act g t = t := by
  constructor
  · intro hf g t ht
    obtain ⟨z,rfl⟩ := D.torsion t ht
    exact hf g z
  · exact fun hf g z => hf g _ (D.μ_pow z)

theorem ratio_torsion (g : G) (b : B) : (D.act g (D.α b) / D.α b) ^ q = 1 := by
  rw [div_pow, ← map_pow, D.base_fixed, div_eq_one]

/-- The vector of exponents given by the action on the chosen roots. -/
def code (g : G) (b : B) : ZMod q :=
  (D.torsion _ (D.ratio_torsion g b)).choose.toAdd

theorem ratio (g : G) (b : B) :
    D.μ (ofAdd (D.code g b)) = D.act g (D.α b) / D.α b :=
  (D.torsion _ (D.ratio_torsion g b)).choose_spec

theorem action (g : G) (b : B) :
    D.act g (D.α b) = D.μ (ofAdd (D.code g b)) * D.α b := by
  rw [D.ratio, div_mul_cancel]

/-- The unmodified cocycle law shows where the torsion action enters. -/
theorem twisted (g h : G) (b : B) :
    D.μ (ofAdd (D.code (g*h) b)) =
      D.act g (D.μ (ofAdd (D.code h b))) * D.μ (ofAdd (D.code g b)) := by
  rw [D.ratio, D.ratio, D.ratio, map_mul, MulAut.mul_apply, map_div, div_mul_div_cancel]

theorem code_mul (fixed : D.Fixed) (g h : G) :
    D.code (g*h) = D.code g + D.code h := by
  funext b
  apply ofAdd.injective
  apply D.injective
  rw [Pi.add_apply, ofAdd_add, map_mul, D.twisted, fixed, mul_comm]

/-- The evaluation homomorphism, with the vector written multiplicatively. -/
def κ (fixed : D.Fixed) : G →* Multiplicative (B → ZMod q) :=
  MonoidHom.mk' (fun g => ofAdd (D.code g)) (fun g h => by
    dsimp only
    rw [D.code_mul fixed, ofAdd_add])

@[simp] theorem κ_apply (fixed : D.Fixed) (g : G) : (D.κ fixed g).toAdd = D.code g := rfl

/-- Alternate qth roots of the same elements give exactly the same readings. -/
theorem other_root (fixed : D.Fixed) (b : B) {x : T} (hx : x ^ q = D.α b ^ q) (g : G) :
    D.act g x / x = D.μ (ofAdd (D.code g b)) := by
  obtain ⟨z,hz⟩ := D.torsion (x / D.α b) (by rw [div_pow, hx, div_eq_one])
  have he : x = D.μ z * D.α b := div_eq_iff_eq_mul.mp hz.symm
  rw [he, map_mul, fixed, D.action g b, mul_left_comm, mul_div_cancel_right]

variable [Fintype B]

/-- The one-coordinate homomorphism read by a scalar probe. -/
def scalar (fixed : D.Fixed) (u : B → ZMod q) : G →* Multiplicative (ZMod q) :=
  MonoidHom.mk' (fun g => ofAdd (Probe.dot u (D.κ fixed g).toAdd)) (by
    intro g h
    simp only [map_mul, toAdd_mul, Probe.dot, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      ofAdd_add])

theorem scalar_apply (fixed : D.Fixed) (u : B → ZMod q) (g : G) :
    (D.scalar fixed u g).toAdd = Probe.dot u (D.κ fixed g).toAdd := rfl

/-- Acting on the product reads the weighted sum of the exponents.
Any natural representatives give this formula. -/
theorem product_ratio (g : G) (u : B → ZMod q) (n : B → ℕ)
    (hn : ∀ b, (n b : ZMod q) = u b) :
    D.act g (∏ b, D.α b ^ n b) / (∏ b, D.α b ^ n b) =
      D.μ (ofAdd (Probe.dot u (D.code g))) := by
  rw [map_prod, ← Finset.prod_div_distrib, Probe.dot, ofAdd_sum, map_prod]
  apply Finset.prod_congr rfl
  intro b _
  rw [map_pow, ← div_pow, ← D.ratio, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, hn]

variable [NeZero q]

/-- A qth root of the weighted product of the fixed elements. -/
def radical (u : B → ZMod q) : T := ∏ b, D.α b ^ rep (u b)

theorem radical_pow (u : B → ZMod q) :
    D.radical u ^ q = ∏ b, (D.α b ^ q) ^ rep (u b) := by
  rw [radical, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro b _
  rw [← pow_mul, pow_mul']

theorem radical_pow_of_roots (β : B → T) (roots : ∀ b, D.α b ^ q = β b)
    (u : B → ZMod q) : D.radical u ^ q = ∏ b, β b ^ rep (u b) := by
  simp only [D.radical_pow, roots]

theorem radical_pow_fixed (u : B → ZMod q) (g : G) :
    D.act g (D.radical u ^ q) = D.radical u ^ q := by
  rw [D.radical_pow, map_prod]
  simp only [map_pow (D.act g) (D.α _ ^ q), D.base_fixed]

/-- The scalar reading for the product is the dot product against the
actual vector homomorphism. -/
theorem radical_action (fixed : D.Fixed) (u : B → ZMod q) (g : G) :
    D.act g (D.radical u) =
      D.μ (ofAdd (Probe.dot u (D.κ fixed g).toAdd)) * D.radical u :=
  div_eq_iff_eq_mul.mp (D.product_ratio g u (fun b => rep (u b)) (fun b => cast_rep (u b)))

theorem same_action_iff (fixed : D.Fixed) (u : B → ZMod q) (g h : G) :
    D.act g (D.radical u) = D.act h (D.radical u) ↔
      Probe.dot u (D.κ fixed g).toAdd = Probe.dot u (D.κ fixed h).toAdd := by
  rw [D.radical_action fixed u g, D.radical_action fixed u h, mul_left_inj,
    D.injective.eq_iff, ofAdd.injective.eq_iff]

/-- Suppose τ records exactly the restriction π to the test group and
the action on the single radical. Its scalar character descends to the
smaller group H, and the two restrictions are jointly injective. -/
theorem descend {H M : Type*} [Group H] [Group M] (fixed : D.Fixed)
    (u : B → ZMod q) (τ : G →* H) (π : H →* M) (onto : Function.Surjective τ)
    (record : ∀ g h, τ g = τ h ↔ π (τ g) = π (τ h) ∧
      D.act g (D.radical u) = D.act h (D.radical u)) :
    ∃ ρ : H →* Multiplicative (ZMod q), Function.Injective (π.prod ρ) ∧
      ∀ g, (ρ (τ g)).toAdd = Probe.dot u (D.κ fixed g).toAdd := by
  have le : τ.ker ≤ (D.scalar fixed u).ker := by
    intro g hg
    have h : τ g = τ 1 := (MonoidHom.mem_ker.mp hg).trans (map_one τ).symm
    apply MonoidHom.mem_ker.mpr
    rw [← map_one (D.scalar fixed u)]
    exact toAdd.injective ((D.same_action_iff fixed u g 1).mp ((record g 1).mp h).2)
  let φ := (⟨D.scalar fixed u, le⟩ : {f : G →* Multiplicative (ZMod q) // τ.ker ≤ f.ker})
  let ρ := τ.liftOfSurjective onto φ
  have hρ (g : G) : ρ (τ g) = D.scalar fixed u g :=
    τ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv onto) φ g
  refine ⟨ρ, ?_, fun g => by rw [hρ, D.scalar_apply]⟩
  intro x y he
  obtain ⟨g,rfl⟩ := onto x
  obtain ⟨h,rfl⟩ := onto y
  rw [MonoidHom.prod_apply, MonoidHom.prod_apply, Prod.mk.injEq, hρ, hρ] at he
  exact (record g h).mpr ⟨he.1, (D.same_action_iff fixed u g h).mpr (congrArg toAdd he.2)⟩

end Radicals
end Selmer.Kummer

#print axioms Selmer.Kummer.Radicals.fixed_iff
#print axioms Selmer.Kummer.Radicals.twisted
#print axioms Selmer.Kummer.Radicals.κ
#print axioms Selmer.Kummer.Radicals.other_root
#print axioms Selmer.Kummer.Radicals.product_ratio
#print axioms Selmer.Kummer.Radicals.radical_pow_of_roots
#print axioms Selmer.Kummer.Radicals.radical_pow_fixed
#print axioms Selmer.Kummer.Radicals.radical_action
#print axioms Selmer.Kummer.Radicals.same_action_iff
#print axioms Selmer.Kummer.Radicals.descend
