import Selmer.Scalar
import Selmer.Coprime
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Determinant

/-!
# The order-p branch of the residual image criterion

The plane is the product used by `Selmer.Scalar` and `Selmer.Coprime`. An
irreducible action over a prime field with an order-p element in its image
has all elementary shears, in the original coordinates. The argument moves
the fixed line to every prescribed direction before invoking the archive's
generation theorem. No faithfulness assumption on the source group is needed.
-/

set_option autoImplicit false
noncomputable section

namespace ECPoints.ResidualImage

open Selmer Selmer.Scalar

variable {G : Type*} [Group G]

/-- Forget invertibility to use the archive's invariant-subspace criterion. -/
abbrev linearAction {K : Type*} [Field K] (ρ : G →* Plane K) :
    G →* Module.End K (K × K) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ

variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "V" => (ZMod p × ZMod p)

private def delta (U : Plane k) : Module.End k V := U.toLinearMap - 1

private lemma fixed_iff (U : Plane k) (v : V) : delta U v = 0 ↔ U v = v :=
  sub_eq_zero

private lemma nontrivial_delta {U : Plane k} (hu : orderOf U = p) : delta U ≠ 0 := by
  intro h
  have he : U = 1 := LinearEquiv.toLinearMap_injective (sub_eq_zero.mp h)
  exact (Fact.out : p.Prime).ne_one (hu.symm.trans (orderOf_eq_one_iff.mpr he))

/-- In dimension two the kernel of the second power already contains
the kernel of every higher power. -/
private lemma delta_square {U : Plane k} (hu : orderOf U = p) (v : V) :
    delta U (delta U v) = 0 := by
  let _ : CharP (Module.End k V) p := charP_of_injective_algebraMap' k p
  have hp : U.toLinearMap ^ p = (1 : Module.End k V) := by
    change (LinearEquiv.automorphismGroup.toLinearMapMonoidHom U) ^ p = _
    have hp' : U ^ p = 1 := (congrArg (U ^ ·) hu).symm.trans (pow_orderOf_eq_one U)
    rw [← map_pow, hp', map_one]
  have h : delta U ^ p = 0 := by
    rw [delta, sub_pow_char_of_commute p (Commute.one_right _), hp, one_pow, sub_self]
  have hker := Module.End.ker_pow_le_ker_pow_finrank (delta U) p
  rw [Module.finrank_prod, Module.finrank_self, show 1 + 1 = (2 : ℕ) from rfl, pow_two] at hker
  exact LinearMap.mem_ker.mp (hker (LinearMap.mem_ker.mpr (by rw [h]; rfl) : v ∈ _))

private lemma fixed_line {U : Plane k} (hu : orderOf U = p)
    {v : V} (hv : v ≠ 0) (hfix : delta U v = 0) :
    Submodule.span k {v} = LinearMap.ker (delta U) := by
  refine Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hfix)) ?_
  have h := Submodule.finrank_lt (LinearMap.ker_eq_top.not.mpr (nontrivial_delta hu))
  rw [Module.finrank_prod, Module.finrank_self] at h
  rw [finrank_span_singleton hv]
  exact Nat.le_of_lt_succ h

/-- A single power realizes any prescribed scalar times the displacement.
This is where primeness of the ground field, beyond its characteristic, enters. -/
private lemma power_move {U : Plane k} (hu : orderOf U = p) (v : V) (a : k) :
    (U ^ a.val) v = v + a • delta U v := by
  have step (n : ℕ) : (U ^ n) v = v + (n : k) • delta U v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', LinearEquiv.mul_apply, ih, map_add, map_smul,
        (fixed_iff U _).mp (delta_square hu v), Nat.cast_succ, add_smul, one_smul,
        add_comm ((n : k) • _), ← add_assoc]
      change U v + _ = v + (U v - v) + _
      rw [add_sub_cancel]
  simpa only [ZMod.natCast_zmod_val] using step a.val

variable (ρ : G →* Plane (ZMod p))

/-- Every direction is fixed by a conjugate of the given element. If `v`
is moved, take a fixed vector `w` that is carried outside the fixed line.
The powers of `ρ u` sweep the other lines through the direction of `ρ g w`. -/
theorem conjugate_fixes (simple : Coprime.SimplePlane (linearAction ρ))
    {u : G} (hu : orderOf (ρ u) = p) (v : V) :
    ∃ h : G, ρ (h * u * h⁻¹) v = v := by
  let N := delta (ρ u)
  by_cases hv : N v = 0
  · exact ⟨1, by simpa only [one_mul, inv_one, mul_one] using (fixed_iff _ _).mp hv⟩
  obtain ⟨g, w, hw, hg⟩ : ∃ (g : G) (w : V), N w = 0 ∧ N (ρ g w) ≠ 0 := by
    by_contra! h
    have stable : ∀ g, ∀ w ∈ LinearMap.ker N, linearAction ρ g w ∈ LinearMap.ker N :=
      fun g w hw => LinearMap.mem_ker.mpr (h g w (LinearMap.mem_ker.mp hw))
    rcases simple (LinearMap.ker N) stable with bot | top
    · have hm : N v ∈ LinearMap.ker N := LinearMap.mem_ker.mpr (delta_square hu v)
      rw [bot, Submodule.mem_bot] at hm
      exact hv hm
    · exact nontrivial_delta hu (LinearMap.ker_eq_top.mp top)
  have span (z : V) (hz : N z = 0) : ∃ a : k, a • N (ρ g w) = z := by
    apply Submodule.mem_span_singleton.mp
    rw [show Submodule.span k {N (ρ g w)} = LinearMap.ker N from
      fixed_line hu hg (delta_square hu _)]
    exact LinearMap.mem_ker.mpr hz
  obtain ⟨a, ha⟩ := span (N v) (delta_square hu _)
  have ha0 : a ≠ 0 := fun h => hv (ha.symm.trans (by rw [h, zero_smul]))
  obtain ⟨b, hb⟩ := span (v - a • ρ g w) (by rw [map_sub, map_smul, ha, sub_self])
  let h := u ^ (b / a).val * g
  have reach : ρ h (a • w) = v := by
    unfold h
    rw [map_smul, map_mul, map_pow,
      LinearEquiv.mul_apply, power_move hu, smul_add, smul_smul, mul_div_cancel₀ _ ha0]
    exact ((sub_eq_iff_eq_add').mp hb.symm).symm
  refine ⟨h, ?_⟩
  calc
    ρ (h * u * h⁻¹) v = ρ (h * u * h⁻¹ * h) (a • w) := by
      rw [map_mul _ (h * u * h⁻¹), LinearEquiv.mul_apply, reach]
    _ = v := by
      rw [inv_mul_cancel_right, map_mul, LinearEquiv.mul_apply, map_smul (ρ u),
        (fixed_iff _ _).mp hw, reach]



/-- All shears in any ordered basis are present. -/
theorem shear_on_pair (simple : Coprime.SimplePlane (linearAction ρ))
    {u : G} (hu : orderOf (ρ u) = p) {v w : V} (hv : v ≠ 0)
    (hw : w ∉ Submodule.span k {v}) (t : k) :
    ∃ g : G, ρ g v = v ∧ ρ g w = w + t • v := by
  obtain ⟨h, hh⟩ := conjugate_fixes ρ simple hu v
  let z := h * u * h⁻¹
  have hz : orderOf (ρ z) = p := by
    unfold z
    rw [map_mul, map_mul, map_inv]
    exact (orderOf_injective (MulAut.conj (ρ h)).toMonoidHom
      (MulAut.conj (ρ h)).injective (ρ u)).trans hu
  have hfix : delta (ρ z) v = 0 := (fixed_iff _ _).mpr hh
  have hw' : delta (ρ z) w ≠ 0 := by
    intro hn
    apply hw
    rw [fixed_line hz hv hfix]
    exact LinearMap.mem_ker.mpr hn
  have htv : t • v ∈ Submodule.span k {delta (ρ z) w} := by
    rw [fixed_line hz hw' (delta_square hz _)]
    exact LinearMap.mem_ker.mpr (by rw [map_smul, hfix, smul_zero])
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp htv
  refine ⟨z ^ a.val, ?_, ?_⟩
  · rw [map_pow, power_move hz, hfix, smul_zero, add_zero]
  · rw [map_pow, power_move hz, ha]

private lemma acts_of_columns {K : Type*} [Field K] {T : Plane K} {a b c d : K}
    (h₀ : T (1, 0) = (a, c)) (h₁ : T (0, 1) = (b, d)) : Acts T a b c d := by
  intro x y
  have e : (x, y) = x • ((1, 0) : K × K) + y • ((0, 1) : K × K) := by
    apply Prod.ext <;> simp
  rw [e, map_add, map_smul, map_smul, h₀, h₁]
  apply Prod.ext <;> simp [mul_comm]

/-- Exactly the two subgroup hypotheses of `Selmer.Scalar.shear_generation`. -/
theorem shears_of_order (simple : Coprime.SimplePlane (linearAction ρ))
    {u : G} (hu : orderOf (ρ u) = p) :
    (∀ t : k, ∃ U ∈ ρ.range, Acts U 1 t 0 1) ∧
    (∀ t : k, ∃ T ∈ ρ.range, Acts T 1 0 t 1) := by
  constructor
  · intro t
    have h12 : ((0, 1) : V) ∉ Submodule.span k {((1, 0) : V)} := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨a, ha⟩
      simpa using congrArg Prod.snd ha
    obtain ⟨g, hg, hw⟩ := shear_on_pair ρ simple hu (by simp) h12 t
    refine ⟨ρ g, ⟨g, rfl⟩, acts_of_columns hg ?_⟩
    simpa using hw
  · intro t
    have h21 : ((1, 0) : V) ∉ Submodule.span k {((0, 1) : V)} := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨a, ha⟩
      simpa using congrArg Prod.fst ha
    obtain ⟨g, hg, hw⟩ := shear_on_pair ρ simple hu (by simp) h21 t
    refine ⟨ρ g, ⟨g, rfl⟩, acts_of_columns ?_ hg⟩
    simpa using hw


section Coordinates

variable {K : Type*} [Field K]

/-- The determinant of a linear equivalence in the archive's product coordinates. -/
theorem det_columns (T : Plane K) :
    (LinearEquiv.det T : K) =
      (T (1, 0)).1 * (T (0, 1)).2 - (T (0, 1)).1 * (T (1, 0)).2 := by
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd _),
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    LinearEquiv.coe_coe, Module.Basis.coe_finTwoProd_repr]
  rfl

theorem det_of_acts {T : Plane K} {a b c d : K} (h : Acts T a b c d) :
    (LinearEquiv.det T : K) = a * d - b * c := by
  rw [det_columns, h 1 0, h 0 1]
  simp

private lemma realize {a b c d : K} (hd : a * d - b * c = 1) :
    ∃ T : Plane K, Acts T a b c d := by
  have hu : IsUnit (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) K).det := by
    rw [Matrix.det_fin_two_of, hd]
    exact isUnit_one
  refine ⟨Matrix.toLinearEquiv (Module.Basis.finTwoProd K) !![a, b; c, d] hu, fun x y => ?_⟩
  rw [Matrix.toLinearEquiv_apply, Matrix.toLin_finTwoProd_apply]

/-- The alternating form used in `Selmer.Coprime` is scaled by the determinant. -/
theorem area (T : Plane K) (v w : K × K) :
    (T v).1 * (T w).2 - (T v).2 * (T w).1 =
      (LinearEquiv.det T : K) * (v.1 * w.2 - v.2 * w.1) := by
  have h : Acts T (T (1, 0)).1 (T (0, 1)).1 (T (1, 0)).2 (T (0, 1)).2 :=
    acts_of_columns rfl rfl
  obtain ⟨x, y⟩ := v
  obtain ⟨z, t⟩ := w
  rw [det_columns, h x y, h z t]
  dsimp only
  ring

theorem full_of_det_ker_le_range (π : G →* Plane K)
    (sl : (LinearEquiv.det : Plane K →* Kˣ).ker ≤ π.range) : Full π := by
  intro a b c d hd
  obtain ⟨T, hT⟩ := realize hd
  have hker : LinearEquiv.det T = 1 := Units.val_eq_one.mp ((det_of_acts hT).trans hd)
  obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp (sl (MonoidHom.mem_ker.mpr hker))
  exact ⟨g, hg.symm ▸ hT⟩

theorem surjective_of_det_ker_le_range (π : G →* Plane K)
    (sl : (LinearEquiv.det : Plane K →* Kˣ).ker ≤ π.range)
    (onto : Function.Surjective (LinearEquiv.det.comp π)) : Function.Surjective π := by
  intro T
  obtain ⟨g, hg⟩ := onto (LinearEquiv.det T)
  change LinearEquiv.det (π g) = _ at hg
  have hker : T * (π g)⁻¹ ∈ (LinearEquiv.det : Plane K →* Kˣ).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hg, mul_inv_cancel]
  obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp (sl hker)
  exact ⟨x * g, by rw [map_mul, hx, inv_mul_cancel_right]⟩

end Coordinates

/-- The determinant kernel is contained in the image, by the archive's generation theorem. -/
theorem det_ker_le_range_of_order (simple : Coprime.SimplePlane (linearAction ρ))
    {u : G} (hu : orderOf (ρ u) = p) :
    (LinearEquiv.det : Plane k →* kˣ).ker ≤ ρ.range := by
  obtain ⟨upper, lower⟩ := shears_of_order ρ simple hu
  intro T hT
  have hd := Units.val_eq_one.mpr (MonoidHom.mem_ker.mp hT)
  rw [det_columns] at hd
  exact shear_generation ρ.range upper lower (acts_of_columns rfl rfl) hd

private theorem finite_range : Finite ρ.range :=
  Finite.of_injective (fun x : ρ.range => (x.val : V → V))
    (fun _ _ h => Subtype.ext (LinearEquiv.ext (congrFun h)))

/-- Cauchy's theorem is applied to the actual finite image even for an infinite source. -/
theorem exists_order (hp : p ∣ Nat.card ρ.range) : ∃ u : G, orderOf (ρ u) = p := by
  let _ := finite_range ρ
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hp
  obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp x.property
  exact ⟨u, by rw [hu, Subgroup.orderOf_coe, hx]⟩

theorem det_ker_le_range (simple : Coprime.SimplePlane (linearAction ρ))
    (hp : p ∣ Nat.card ρ.range) :
    (LinearEquiv.det : Plane k →* kˣ).ker ≤ ρ.range := by
  obtain ⟨u, hu⟩ := exists_order ρ hp
  exact det_ker_le_range_of_order ρ simple hu

/-- `Full` is the archive's predicate for containing every determinant-one matrix. -/
theorem full (simple : Coprime.SimplePlane (linearAction ρ))
    (hp : p ∣ Nat.card ρ.range) : Full ρ :=
  full_of_det_ker_le_range ρ (det_ker_le_range ρ simple hp)

/-- The entire general linear group occurs if the determinant character is onto. -/
theorem surjective (simple : Coprime.SimplePlane (linearAction ρ))
    (hp : p ∣ Nat.card ρ.range) (onto : Function.Surjective (LinearEquiv.det.comp ρ)) :
    Function.Surjective ρ :=
  surjective_of_det_ker_le_range ρ (det_ker_le_range ρ simple hp) onto


/-- Irreducibility descends to the image. -/
theorem simple_on_range (simple : Coprime.SimplePlane (linearAction ρ)) :
    Coprime.SimplePlane (linearAction ρ.range.subtype) := by
  intro W stable
  exact simple W (fun g => stable ⟨ρ g, g, rfl⟩)

/-- A split involution descends to the image. -/
theorem split_on_range (split : Coprime.SplitInvolution (linearAction ρ)) :
    Coprime.SplitInvolution (linearAction ρ.range.subtype) := by
  obtain ⟨c, hc⟩ := split
  exact ⟨⟨ρ c, c, rfl⟩, hc⟩

/-- The finite image version of the second branch. Elements of determinant one
other than the identity fix no nonzero vectors, and at least one such element exists.
This uses the split involution only in the second branch. -/
theorem coprime_branch (simple : Coprime.SimplePlane (linearAction ρ))
    (hp : ¬ p ∣ Nat.card ρ.range) (split : Coprime.SplitInvolution (linearAction ρ))
    (odd : (2 : k) ≠ 0) :
    (∀ T : ρ.range, LinearEquiv.det T.val = 1 →
      ((∀ v : V, T.val v = v → v = 0) ↔ T ≠ 1)) ∧
    (∃ T : ρ.range, LinearEquiv.det T.val = 1 ∧ ∀ v : V, T.val v = v → v = 0) := by
  let _ := finite_range ρ
  let _ := Fintype.ofFinite ρ.range
  have order : (Fintype.card ρ.range : k) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card, ne_eq, ZMod.natCast_eq_zero_iff]
    exact hp
  have half : (2 : k)⁻¹ + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ odd]
  have faithful : Function.Injective (linearAction ρ.range.subtype) :=
    fun _ _ h => Subtype.ext (LinearEquiv.toLinearMap_injective h)
  refine Coprime.silent_elements (linearAction ρ.range.subtype) order
    (simple_on_range ρ simple) (split_on_range ρ split) half faithful
    (LinearEquiv.det.comp ρ.range.subtype) ?_
  intro T hT v w
  change LinearEquiv.det T.val = 1 at hT
  have h := area T.val v w
  rw [hT, Units.val_one, one_mul] at h
  exact h

/-- Residual-image alternatives in the image-removal argument. The assumptions
are separated so the order-p route can be used without oddness or an involution. -/
theorem image_dichotomy (simple : Coprime.SimplePlane (linearAction ρ))
    (onto : Function.Surjective (LinearEquiv.det.comp ρ))
    (split : Coprime.SplitInvolution (linearAction ρ)) (odd : (2 : k) ≠ 0) :
    Function.Surjective ρ ∨
    (¬ p ∣ Nat.card ρ.range) ∧
    (∀ T : ρ.range, LinearEquiv.det T.val = 1 →
      ((∀ v : V, T.val v = v → v = 0) ↔ T ≠ 1)) ∧
    (∃ T : ρ.range, LinearEquiv.det T.val = 1 ∧ ∀ v : V, T.val v = v → v = 0) := by
  by_cases hp : p ∣ Nat.card ρ.range
  · exact Or.inl (surjective ρ simple hp onto)
  · exact Or.inr ⟨hp, coprime_branch ρ simple hp split odd⟩

#print axioms conjugate_fixes
#print axioms shear_on_pair
#print axioms shears_of_order
#print axioms det_ker_le_range_of_order
#print axioms full
#print axioms surjective
#print axioms coprime_branch
#print axioms image_dichotomy

end ECPoints.ResidualImage
