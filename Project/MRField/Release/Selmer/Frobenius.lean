import MRField.Release.Selmer.Translation

/-!
# Corrected Frobenius values

The coefficient of a cup product transforms by the similitude character χ.
We work on the whole group, where χ and the action on W may be nontrivial.
The input includes a primitive b for the cups, with no symmetry assumption.
Averaging enforces the symmetry, after which correction at a fixed point of
the affine action gives a Hermitian matrix when χ = 1.
-/

set_option autoImplicit false

namespace Selmer.Frobenius
open Matrix

variable {R W Γ ι : Type*} [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
  [Group Γ] {f : Translation.Form R W}

private lemma star_pair (f : Translation.Form R W) (a b : W) :
    star (f.pair a b) = -f.pair b a := by
  rw [f.skew a b, neg_neg]

private lemma add_right (f : Translation.Form R W) (a b d : W) :
    f.pair a (b + d) = f.pair a b + f.pair a d := by
  rw [f.skew (b + d) a, f.add, star_add, neg_add, star_pair, star_pair, neg_neg, neg_neg]

private lemma sub_left (f : Translation.Form R W) (a b d : W) :
    f.pair (a - b) d = f.pair a d - f.pair b d := by
  apply eq_sub_iff_add_eq.mpr
  rw [← f.add, sub_add_cancel]

/-- The inhomogeneous equations for dx = 0 and db = x ∪ x.
The action on the values of the form is multiplication by χ. -/
structure Cochain (f : Translation.Form R W) (Γ ι : Type*) [Group Γ] where
  L : Γ →* Module.End R W
  χ : Γ →* R
  χ_star : ∀ g, star (χ g) = χ g
  sim : ∀ g a b, f.pair (L g a) (L g b) = χ g * f.pair a b
  x : Γ → ι → W
  b : Γ → Matrix ι ι R
  x_mul : ∀ g h i, x (g*h) i = x g i + L g (x h i)
  b_mul : ∀ g h i j, b (g*h) i j =
    b g i j + χ g * b h i j - f.pair (x g i) (L g (x h j))

namespace Cochain
variable (c : Cochain f Γ ι)

/-- The symmetry appropriate to a primitive of a cup of one-cocycles. -/
def Symmetric : Prop := ∀ g i j,
  star (c.b g j i) = c.b g i j + f.pair (c.x g i) (c.x g j)

/-- The differential of the pointwise bracket supplies the two cross terms. -/
theorem bracket_mul (g h : Γ) (i j : ι) :
    f.pair (c.x (g*h) i) (c.x (g*h) j) =
      f.pair (c.x g i) (c.x g j) + c.χ g * f.pair (c.x h i) (c.x h j) +
      f.pair (c.x g i) (c.L g (c.x h j)) + f.pair (c.L g (c.x h i)) (c.x g j) := by
  rw [c.x_mul, c.x_mul, f.add, add_right, add_right, c.sim]
  abel

private lemma half_fixed {t : R} (half : t + t = 1) : star t = t := by
  have hs : star t + star t = 1 := by rw [← star_add, half, star_one]
  calc
    star t = star t * (t+t) := by rw [half, mul_one]
    _ = (star t + star t) * t := by ring
    _ = t := by rw [hs, one_mul]

/-- Average b with bᴴ − [x,x]. Both are primitives of the same cup. -/
def symmetrize {t : R} (half : t + t = 1) : Cochain f Γ ι where
  L := c.L
  χ := c.χ
  χ_star := c.χ_star
  sim := c.sim
  x := c.x
  x_mul := c.x_mul
  b g := Matrix.of fun i j =>
    t * (c.b g i j + star (c.b g j i) - f.pair (c.x g i) (c.x g j))
  b_mul := by
    intro g h i j
    simp only [Matrix.of_apply, c.b_mul, c.bracket_mul, star_sub, star_add,
      StarMul.star_mul, c.χ_star, star_pair]
    conv_rhs => rhs; rw [← one_mul (f.pair _ _), ← half]
    ring

theorem symmetrize_symmetric {t : R} (half : t + t = 1) :
    (c.symmetrize half).Symmetric := by
  intro g i j
  simp only [symmetrize, Matrix.of_apply, StarMul.star_mul, half_fixed half,
    star_sub, star_add, star_star, star_pair]
  conv_rhs => rhs; rw [← one_mul (f.pair _ _), ← half]
  ring

/-- A primitive of the x's at one element. -/
def Primitive (g : Γ) (u : ι → W) : Prop := ∀ i, c.x g i = c.L g (u i) - u i

/-- The affine action with linear part L and translation part −x. -/
def transport (g : Γ) (u : ι → W) : ι → W := fun i => c.L g (u i) - c.x g i

lemma transport_mul (g h : Γ) (u : ι → W) :
    c.transport (g*h) u = c.transport g (c.transport h u) := by
  funext i
  simp only [transport, map_mul, Module.End.mul_apply, map_sub, c.x_mul]
  abel

lemma primitive_iff (g : Γ) (u : ι → W) :
    c.Primitive g u ↔ c.transport g u = u := by
  constructor
  · intro hu
    funext i
    rw [transport, hu i, sub_sub_cancel]
  · intro hu i
    exact eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add'.mp (congrFun hu i)).symm

/-- The corrected cochain b − u ∪ x. -/
def Z (g : Γ) (u : ι → W) : Matrix ι ι R :=
  Matrix.of fun i j => c.b g i j - f.pair (u i) (c.x g j)

lemma Z_apply (g : Γ) (u : ι → W) (i j : ι) :
    c.Z g u i j = c.b g i j - f.pair (u i) (c.x g j) := rfl

/-- Product formula before imposing any local triviality. -/
theorem Z_mul_transport (g h : Γ) (u : ι → W) :
    c.Z (g*h) (c.transport g u) =
      c.Z g (c.transport g u) + c.χ g • c.Z h u := by
  ext i j
  simp only [Z_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, transport,
    c.b_mul, c.x_mul, add_right, sub_left, c.sim, mul_sub]
  abel

theorem Z_mul {g : Γ} {u : ι → W} (hu : c.Primitive g u) (h : Γ) :
    c.Z (g*h) u = c.Z g u + c.χ g • c.Z h u := by
  simpa only [(c.primitive_iff g u).mp hu] using c.Z_mul_transport g h u

/-- Restricting along any local homomorphism on which x = du gives a
one-cocycle for the scalar action through χ. -/
theorem Z_local_cocycle {D : Type*} [Group D] (loc : D →* Γ) {u : ι → W}
    (hu : ∀ g, c.Primitive (loc g) u) (g h : D) :
    c.Z (loc (g*h)) u = c.Z (loc g) u + c.χ (loc g) • c.Z (loc h) u := by
  rw [map_mul, c.Z_mul (hu g)]

/-- At a general element the symmetry defect is an explicit coboundary. -/
theorem Z_adjoint_sub (hs : c.Symmetric) {g : Γ} {u : ι → W} (hu : c.Primitive g u) :
    (c.Z g u)ᴴ - c.Z g u =
      (c.χ g - 1) • Matrix.of fun i j => f.pair (u i) (u j) := by
  ext i j
  have huv (k : ι) : c.L g (u k) = c.x g k + u k := (eq_sub_iff_add_eq.mp (hu k)).symm
  rw [Matrix.sub_apply, Matrix.conjTranspose_apply, Z_apply, Z_apply, star_sub, hs,
    star_pair, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, sub_mul, one_mul,
    ← c.sim, huv i, huv j, f.add, add_right, add_right]
  abel

theorem Z_hermitian (hs : c.Symmetric) {g : Γ} (hg : c.χ g = 1)
    {u : ι → W} (hu : c.Primitive g u) : (c.Z g u)ᴴ = c.Z g u := by
  rw [← sub_eq_zero, c.Z_adjoint_sub hs hu, hg, sub_self, zero_smul]

/-- Changing a local primitive for x changes the correction by a coboundary,
even if the primitives are not unique. -/
theorem Z_change_primitive {g : Γ} {u v : ι → W}
    (hu : c.Primitive g u) (hv : c.Primitive g v) :
    c.Z g v - c.Z g u =
      (c.χ g - 1) • Matrix.of fun i j => f.pair (u i - v i) (u j) := by
  ext i j
  have hu' (k : ι) := (eq_sub_iff_add_eq.mp (hu k)).symm
  have hv' (k : ι) := (eq_sub_iff_add_eq.mp (hv k)).symm
  have hinv : c.L g (u i - v i) = u i - v i := by
    rw [map_sub, hu' i, hv' i, add_sub_add_left_eq_sub]
  rw [Matrix.sub_apply, Z_apply, Z_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, sub_mul, one_mul, ← c.sim, hinv, hu' j, add_right, sub_left]
  abel

theorem Z_independent {g : Γ} (hg : c.χ g = 1) {u v : ι → W}
    (hu : c.Primitive g u) (hv : c.Primitive g v) : c.Z g u = c.Z g v := by
  rw [← sub_eq_zero, c.Z_change_primitive hv hu, hg, sub_self, zero_smul]

/-- Transport of the primitive under a change of local embedding. -/
theorem primitive_conj {g : Γ} {u : ι → W} (hu : c.Primitive g u) (τ : Γ) :
    c.Primitive (τ * g * τ⁻¹) (c.transport τ u) := by
  rw [c.primitive_iff, ← c.transport_mul, mul_assoc (τ*g), inv_mul_cancel,
    mul_one, c.transport_mul, (c.primitive_iff g u).mp hu]

theorem χ_conj (g τ : Γ) : c.χ (τ * g * τ⁻¹) = c.χ g := by
  rw [map_mul, map_mul, mul_comm (c.χ τ), mul_assoc, ← map_mul, mul_inv_cancel,
    map_one, mul_one]

/-- Apply the two product formulas to (τ g τ⁻¹) τ = τ g. -/
theorem Z_conj {g : Γ} (hg : c.χ g = 1) {u : ι → W} (hu : c.Primitive g u) (τ : Γ) :
    c.Z (τ * g * τ⁻¹) (c.transport τ u) = c.χ τ • c.Z g u := by
  have h := c.Z_mul (c.primitive_conj hu τ) τ
  rw [mul_assoc (τ*g), inv_mul_cancel, mul_one, c.Z_mul_transport, c.χ_conj,
    hg, one_smul, add_comm (c.Z τ _)] at h
  exact add_right_cancel h.symm

/-- The two algebraic properties of a marked silent Frobenius used here. -/
def Silent (g : Γ) : Prop := c.χ g = 1 ∧ Function.Bijective (fun w => c.L g w - w)

private lemma L_bijective (g : Γ) : Function.Bijective (c.L g) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨c.L g⁻¹, ?_, ?_⟩
  · intro w
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  · intro w
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem silent_conj {g : Γ} (hg : c.Silent g) (τ : Γ) : c.Silent (τ * g * τ⁻¹) := by
  refine ⟨(c.χ_conj g τ).trans hg.1, ?_⟩
  apply (Function.Bijective.of_comp_iff _ (c.L_bijective τ)).mp
  have eq : (fun w => c.L (τ * g * τ⁻¹) w - w) ∘ c.L τ =
      c.L τ ∘ (fun w => c.L g w - w) := by
    funext w
    rw [Function.comp_apply, Function.comp_apply, ← Module.End.mul_apply, ← map_mul,
      mul_assoc (τ*g), inv_mul_cancel, mul_one, map_mul, Module.End.mul_apply, map_sub]
  rw [eq]
  exact (c.L_bijective τ).comp hg.2

/-- On silent elements this is (L_g − 1)⁻¹ x(g). -/
noncomputable def primitive (g : Γ) : ι → W :=
  fun i => Function.invFun (fun w => c.L g w - w) (c.x g i)

theorem primitive_spec {g : Γ} (hg : c.Silent g) : c.Primitive g (c.primitive g) :=
  fun i => (Function.invFun_eq (hg.2.surjective (c.x g i))).symm

theorem primitive_unique {g : Γ} (hg : c.Silent g) {u : ι → W} (hu : c.Primitive g u) :
    c.primitive g = u := by
  funext i
  exact hg.2.injective (((c.primitive_spec hg) i).symm.trans (hu i))

theorem primitive_conjugate {g : Γ} (hg : c.Silent g) (τ : Γ) :
    c.primitive (τ * g * τ⁻¹) = c.transport τ (c.primitive g) :=
  c.primitive_unique (c.silent_conj hg τ) (c.primitive_conj (c.primitive_spec hg) τ)

/-- Canonical corrected value at a silent Frobenius. -/
noncomputable def value (g : Γ) : Matrix ι ι R := c.Z g (c.primitive g)

theorem value_hermitian (hs : c.Symmetric) {g : Γ} (hg : c.Silent g) :
    (c.value g)ᴴ = c.value g :=
  c.Z_hermitian hs hg.1 (c.primitive_spec hg)

theorem value_conj {g : Γ} (hg : c.Silent g) (τ : Γ) :
    c.value (τ * g * τ⁻¹) = c.χ τ • c.value g := by
  rw [value, c.primitive_conjugate hg, c.Z_conj hg.1 (c.primitive_spec hg)]
  rfl

theorem value_class {g : Γ} (hg : c.Silent g) {τ : Γ} (hτ : c.χ τ = 1) :
    c.value (τ * g * τ⁻¹) = c.value g := by
  rw [c.value_conj hg, hτ, one_smul]

/-- In a finite unramified quotient, the primitive obtained from one
Frobenius works on the whole local group. Inertia may remain nontrivial
in the local group itself. -/
theorem local_unramified {D : Type*} [Group D] (loc : D →* Γ) (I : Subgroup D) (F : D)
    (gen : ∀ g : D, ∃ (n : ℕ) (a : D), a ∈ I ∧ g = F^n * a)
    (silent : c.Silent (loc F))
    (inert : ∀ a ∈ I, c.L (loc a) = 1 ∧ c.χ (loc a) = 1 ∧
      c.x (loc a) = 0 ∧ c.b (loc a) = 0) :
    (∀ g, c.Primitive (loc g) (c.primitive (loc F))) ∧
    (∀ g, c.χ (loc g) = 1) ∧
    (∀ i j a, a ∈ I → c.Z (loc a) (c.primitive (loc F)) i j = 0) := by
  let u := c.primitive (loc F)
  have fixF := (c.primitive_iff (loc F) u).mp (c.primitive_spec silent)
  have all (g : D) : c.transport (loc g) u = u ∧ c.χ (loc g) = 1 := by
    obtain ⟨n,a,ha,rfl⟩ := gen g
    induction n with
    | zero =>
      obtain ⟨hL,hχ,hx,_⟩ := inert a ha
      rw [pow_zero, one_mul]
      exact ⟨by funext i; simp [transport, hL, hx], hχ⟩
    | succ n ih =>
      rw [pow_succ', mul_assoc, map_mul, c.transport_mul, ih.1, map_mul, ih.2,
        silent.1, mul_one]
      exact ⟨fixF, rfl⟩
  refine ⟨fun g => (c.primitive_iff (loc g) u).mpr (all g).1, fun g => (all g).2, ?_⟩
  intro i j a ha
  obtain ⟨_,_,hx,hb⟩ := inert a ha
  simp [Z_apply, hb, hx]

/-- Normalizing b by a scalar-valued matrix of one-cocycles preserves
the cup equation. The values of Z change by the very same cocycle. -/
def normalize (a : Γ → Matrix ι ι R) (ha : ∀ g h, a (g*h) = a g + c.χ g • a h) :
    Cochain f Γ ι where
  L := c.L
  χ := c.χ
  χ_star := c.χ_star
  sim := c.sim
  x := c.x
  x_mul := c.x_mul
  b g := c.b g - a g
  b_mul := by
    intro g h i j
    simp only [ha, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      c.b_mul, mul_sub]
    abel

theorem normalize_symmetric (hs : c.Symmetric) (a : Γ → Matrix ι ι R)
    (ha : ∀ g h, a (g*h) = a g + c.χ g • a h) (herm : ∀ g, (a g)ᴴ = a g) :
    (c.normalize a ha).Symmetric := by
  intro g i j
  have h : star (a g j i) = a g i j := congrArg (fun M => M i j) (herm g)
  simp only [normalize, Matrix.sub_apply, star_sub, hs g i j, h]
  abel

theorem normalize_Z (a : Γ → Matrix ι ι R)
    (ha : ∀ g h, a (g*h) = a g + c.χ g • a h) (g : Γ) (u : ι → W) :
    (c.normalize a ha).Z g u = c.Z g u - a g := by
  ext i j
  simp only [Z_apply, normalize, Matrix.sub_apply]
  abel

/-- Over a finite coefficient module, invertibility of L − 1 follows
from the absence of fixed vectors on reduction modulo a nilpotent ideal.
The residual module only needs its additive structure. -/
theorem silent_of_residue [Finite W] {V : Type*} [AddCommGroup V]
    {g : Γ} (hg : c.χ g = 1) {I : Ideal R} {n : ℕ} (nil : I ^ n = 0)
    (ρ : W →+ V) (onto : Function.Surjective ρ)
    (ker : ∀ w, ρ w = 0 → w ∈ I • (⊤ : Submodule R W))
    (S : V →+ V) (action : ∀ w, ρ (c.L g w) = S (ρ w))
    (silent : ∀ v, S v = v → v = 0) : c.Silent g := by
  haveI : Finite V := Finite.of_surjective ρ onto
  have res : Function.Surjective (fun v => S v - v) := by
    apply Finite.surjective_of_injective
    intro a b hab
    apply sub_eq_zero.mp
    apply silent
    rw [map_sub]
    change S a - a = S b - b at hab
    rw [sub_eq_iff_eq_add.mp hab]
    abel
  let T : Module.End R W := c.L g - 1
  have lift : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply Translation.nilpotent_lift _ nil
    apply top_unique
    intro y _
    obtain ⟨v,hv⟩ := res (ρ y)
    obtain ⟨w,rfl⟩ := onto v
    refine Submodule.mem_sup.mpr ⟨T w, LinearMap.mem_range.mpr ⟨w,rfl⟩,
      y - T w, ker _ ?_, by abel⟩
    rw [map_sub, sub_eq_zero]
    change ρ y = ρ (c.L g w - w)
    rw [map_sub, action]
    exact hv.symm
  exact ⟨hg, Finite.injective_iff_surjective.mpr lift, lift⟩

section Restriction

variable {U : Type*} [Group U] (inc : U →* Γ)
  (hL : ∀ u, c.L (inc u) = 1) (hχ : ∀ u, c.χ (inc u) = 1)

/-- The simultaneous kernel carries exactly the restricted cochain
used in the commutator calculation. -/
def restrict : Translation.Cochain f U ι where
  x u := c.x (inc u)
  b u := c.b (inc u)
  x_mul := by
    intro u v
    funext i
    rw [map_mul, c.x_mul, hL, Module.End.one_apply, Pi.add_apply]
  b_mul := by
    intro u v i j
    rw [map_mul, c.b_mul, hχ, one_mul, hL, Module.End.one_apply]

variable [Fintype ι] {e z : W} {t : R} {A : Type*} [CommGroup A]

include hL hχ

/-- One commutator word translates the canonical corrected value at
every silent element. It preserves all abelian quotients of U, including
ones whose characters need not extend to the ambient group. -/
theorem value_translate (η : U →* A)
    (surj : Function.Surjective (fun u => c.x (inc u)))
    (unitPair : f.pair e z = 1) (half : t + t = 1)
    (H : Matrix ι ι R) (hH : Hᴴ = H) :
    ∃ l : List (U × U), l.length = Fintype.card ι ∧ η (Translation.word l) = 1 ∧
      (∀ g : Γ, c.Silent g →
        let g' := inc (Translation.word l) * g
        c.Silent g' ∧ c.L g' = c.L g ∧ c.x g' = c.x g ∧ c.value g' = c.value g + H) := by
  obtain ⟨l,hl,hx,hb⟩ :=
    ((c.restrict inc hL hχ).hermitian_iff surj unitPair half H).mp hH
  let w := inc (Translation.word l)
  change c.x w = 0 at hx
  change c.b w = H at hb
  refine ⟨l, hl, Translation.Cochain.word_abelian η l, ?_⟩
  intro g hg
  have hL' : c.L (w*g) = c.L g := by rw [map_mul, show c.L w = 1 from hL _, one_mul]
  have hχ' : c.χ (w*g) = 1 := by rw [map_mul, show c.χ w = 1 from hχ _, one_mul, hg.1]
  have hX : c.x (w*g) = c.x g := by
    funext i
    rw [c.x_mul, hx, Pi.zero_apply, zero_add, show c.L w = 1 from hL _, Module.End.one_apply]
  have hg' : c.Silent (w*g) := ⟨hχ', by rw [hL']; exact hg.2⟩
  refine ⟨hg', hL', hX, ?_⟩
  have hu : c.primitive (w*g) = c.primitive g := by
    unfold primitive
    rw [hX, hL']
  change c.value (w*g) = c.value g + H
  ext i j
  rw [value, value, hu, Matrix.add_apply, Z_apply, Z_apply, hX, c.b_mul, hb, hx,
    Pi.zero_apply, f.zero_left, sub_zero, show c.χ w = 1 from hχ _, one_mul]
  abel

/-- Given the scalar and transpose convention in equation (6), move
the second marked Frobenius to realize any prescribed Hermitian target.
No assertion of prime existence or of local reciprocity is used here. -/
theorem realize_difference (η : U →* A)
    (surj : Function.Surjective (fun u => c.x (inc u)))
    (unitPair : f.pair e z = 1) (half : t + t = 1)
    (hs : c.Symmetric) {g₀ g₁ : Γ} (h₀ : c.Silent g₀) (h₁ : c.Silent g₁)
    {r s : R} (unit : r * s = 1) (fixed : star r = r)
    (B : Matrix ι ι R) (hB : Bᴴ = B) :
    ∃ l : List (U × U), l.length = Fintype.card ι ∧ η (Translation.word l) = 1 ∧
      let g' := inc (Translation.word l) * g₁
      c.Silent g' ∧ c.L g' = c.L g₁ ∧ c.x g' = c.x g₁ ∧
        r • (c.value g' - c.value g₀)ᵀ = B := by
  have fs : star s = s := by
    have he := congrArg star unit
    rw [StarMul.star_mul, fixed, star_one] at he
    calc
      star s = star s * (r * s) := by rw [unit, mul_one]
      _ = s := by rw [← mul_assoc, he, one_mul]
  have ht : (Bᵀ)ᴴ = Bᵀ := by
    ext i j
    exact congrArg (fun M => M j i) hB
  let H := s • Bᵀ + c.value g₀ - c.value g₁
  have hH : Hᴴ = H := by
    unfold H
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, ht, fs, c.value_hermitian hs h₀, c.value_hermitian hs h₁]
  obtain ⟨l,hl,hη,h⟩ := c.value_translate inc hL hχ η surj unitPair half H hH
  obtain ⟨hg,hL',hx,hv⟩ := h g₁ h₁
  refine ⟨l, hl, hη, hg, hL', hx, ?_⟩
  rw [hv, show c.value g₁ + H - c.value g₀ = s • Bᵀ by unfold H; abel,
    Matrix.transpose_smul, Matrix.transpose_transpose, smul_smul, unit, one_smul]

end Restriction
end Cochain
end Selmer.Frobenius

#print axioms Selmer.Frobenius.Cochain.symmetrize_symmetric
#print axioms Selmer.Frobenius.Cochain.Z_local_cocycle
#print axioms Selmer.Frobenius.Cochain.Z_change_primitive
#print axioms Selmer.Frobenius.Cochain.local_unramified
#print axioms Selmer.Frobenius.Cochain.normalize_symmetric
#print axioms Selmer.Frobenius.Cochain.silent_of_residue
#print axioms Selmer.Frobenius.Cochain.value_hermitian
#print axioms Selmer.Frobenius.Cochain.value_conj
#print axioms Selmer.Frobenius.Cochain.realize_difference
