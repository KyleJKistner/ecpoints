import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Commutator translations for a matrix of cup-product primitives

The input is a group on which the old action is trivial. We assume the
restricted cocycle law for x and the restricted cochain identity for b.
No linearity or symmetry is assumed of b. First we identify its exact
values on words in commutators. Joint surjectivity of x and one unit
pairing then realize every matrix M + Mᴴ with at most one commutator per
column. When 2 is invertible these are precisely the Hermitian matrices.
-/

set_option autoImplicit false

namespace Selmer.Translation
open Matrix

variable {R W U ι : Type*} [CommRing R] [StarRing R]
  [AddCommGroup W] [Module R W] [Group U]

/-- A skew-Hermitian form, linear in the first argument.
Skew symmetry determines the rules in the second argument. -/
structure Form (R W : Type*) [CommRing R] [StarRing R]
    [AddCommGroup W] [Module R W] where
  pair : W → W → R
  add : ∀ x y z, pair (x+y) z = pair x z + pair y z
  smul : ∀ (r : R) x y, pair (r • x) y = r * pair x y
  skew : ∀ x y, pair y x = -star (pair x y)

variable (f : Form R W)

@[simp] theorem Form.zero_left (y : W) : f.pair 0 y = 0 := by
  simpa using f.smul 0 y y

@[simp] theorem Form.zero_right (x : W) : f.pair x 0 = 0 := by
  rw [f.skew, f.zero_left, star_zero, neg_zero]

theorem Form.smul_right (r : R) (x y : W) :
    f.pair x (r • y) = star r * f.pair x y := by
  rw [f.skew, f.smul, f.skew x y, StarMul.star_mul, star_neg, star_star]
  ring

/-- The two-coordinate form with the usual alternating matrix and star
on the second variable. -/
def plane (R : Type*) [CommRing R] [StarRing R] : Form R (R × R) where
  pair x y := x.1 * star y.2 - x.2 * star y.1
  add x y z := by simp only [Prod.fst_add, Prod.snd_add]; ring
  smul r x y := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  skew x y := by simp only [star_sub, StarMul.star_mul, star_star]; ring

theorem plane_unit : (plane R).pair (1, 0) (0, 1) = 1 := by
  simp [plane]

/-- The two identities on the common kernel. -/
structure Cochain (f : Form R W) (U ι : Type*) [Group U] where
  x : U → ι → W
  b : U → Matrix ι ι R
  x_mul : ∀ u v, x (u*v) = x u + x v
  b_mul : ∀ u v i j, b (u*v) i j =
    b u i j + b v i j - f.pair (x u i) (x v j)

def bracket (u v : U) := u * v * u⁻¹ * v⁻¹

/-- Ordered product. No commutativity of the source group is needed. -/
def word : List (U × U) → U
  | [] => 1
  | (u,v) :: rest => bracket u v * word rest

namespace Cochain
variable {f} (c : Cochain f U ι)

@[simp] theorem x_one : c.x 1 = 0 := by
  have h := c.x_mul 1 1
  rw [one_mul] at h
  exact add_left_cancel (show c.x 1 + c.x 1 = c.x 1 + 0 by rw [← h, add_zero])

@[simp] theorem b_one : c.b 1 = 0 := by
  ext i j
  have h := c.b_mul 1 1 i j
  simp only [one_mul, c.x_one, Pi.zero_apply, Form.zero_left, sub_zero] at h
  apply add_left_cancel (a := c.b 1 i j)
  rw [← h, Matrix.zero_apply, add_zero]

theorem swap (u v : U) : bracket u v * (v * u) = u * v := by
  simp [bracket, mul_assoc]

@[simp] theorem x_bracket (u v : U) : c.x (bracket u v) = 0 := by
  have h := congrArg c.x (swap u v)
  rw [c.x_mul, c.x_mul, c.x_mul, add_comm (c.x v)] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

theorem b_bracket (u v : U) (i j : ι) :
    c.b (bracket u v) i j =
      -f.pair (c.x u i) (c.x v j) - star (f.pair (c.x u j) (c.x v i)) := by
  have h := c.b_mul (bracket u v) (v * u) i j
  rw [swap, c.b_mul, c.b_mul, c.x_bracket, Pi.zero_apply, f.zero_left,
    sub_zero, f.skew (c.x u j) (c.x v i)] at h
  rw [eq_sub_iff_add_eq.mpr h.symm]
  abel

@[simp] theorem x_word (l : List (U × U)) : c.x (word l) = 0 := by
  induction l with
  | nil => exact c.x_one
  | cons a l ih =>
    rcases a with ⟨u,v⟩
    rw [word, c.x_mul, c.x_bracket, ih, zero_add]

theorem b_translate (l : List (U × U)) (u : U) :
    c.b (word l * u) = c.b (word l) + c.b u := by
  ext i j
  rw [c.b_mul, c.x_word, Pi.zero_apply, f.zero_left, sub_zero, Matrix.add_apply]

theorem b_cons (u v : U) (l : List (U × U)) :
    c.b (word ((u,v) :: l)) = c.b (bracket u v) + c.b (word l) := by
  ext i j
  rw [word, c.b_mul, c.x_bracket, Pi.zero_apply, f.zero_left, sub_zero, Matrix.add_apply]

/-- Necessity holds without any surjectivity assumptions. -/
theorem b_word_hermitian (l : List (U × U)) :
    (c.b (word l))ᴴ = c.b (word l) := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    rcases a with ⟨u,v⟩
    rw [c.b_cons, Matrix.conjTranspose_add, ih]
    congr 1
    ext i j
    rw [Matrix.conjTranspose_apply, c.b_bracket, c.b_bracket,
      star_sub, star_neg, star_star]
    abel

/-- One column of M and its adjoint row, including their common diagonal entry. -/
private theorem column [DecidableEq ι] (surj : Function.Surjective c.x)
    {e z : W} (unitPair : f.pair e z = 1) (M : Matrix ι ι R) (k : ι) :
    ∃ u v : U, ∀ i j,
      c.b (bracket u v) i j =
        (if j = k then M i j else 0) + (if i = k then star (M j i) else 0) := by
  obtain ⟨u,hu⟩ := surj (fun i => (-M i k) • e)
  obtain ⟨v,hv⟩ := surj (fun j => if j = k then z else 0)
  refine ⟨u,v,?_⟩
  intro i j
  rw [c.b_bracket, hu, hv]
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [-neg_smul, hi, hj, f.smul, unitPair, sub_eq_add_neg]

/-- Realize a specified partial sum using exactly one commutator
per selected index. The list records an actual ordered product. -/
private theorem columns [DecidableEq ι] (surj : Function.Surjective c.x)
    {e z : W} (unitPair : f.pair e z = 1) (M : Matrix ι ι R) (s : Finset ι) :
    ∃ l : List (U × U), l.length = s.card ∧ ∀ i j,
      c.b (word l) i j =
        (if j ∈ s then M i j else 0) + (if i ∈ s then star (M j i) else 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp [word]⟩
  | @insert k s hk ih =>
    obtain ⟨l,hl,bl⟩ := ih
    obtain ⟨u,v,h⟩ := c.column surj unitPair M k
    refine ⟨(u,v) :: l, by simp [hl,hk], ?_⟩
    intro i j
    rw [c.b_cons, Matrix.add_apply, h i j, bl i j]
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp [hi,hj,hk]
    abel

theorem realize_sum [Fintype ι] (surj : Function.Surjective c.x)
    {e z : W} (unitPair : f.pair e z = 1) (M : Matrix ι ι R) :
    ∃ l : List (U × U), l.length = Fintype.card ι ∧
      c.b (word l) = M + Mᴴ := by
  classical
  obtain ⟨l,hl,bl⟩ := c.columns surj unitPair M Finset.univ
  refine ⟨l,hl,?_⟩
  ext i j
  simpa using bl i j

private theorem half_fixed {h : R} (half : h + h = 1) : star h = h := by
  have hs : star h + star h = 1 := by rw [← star_add, half, star_one]
  calc
    star h = star h * (h + h) := by rw [half, mul_one]
    _ = (star h + star h) * h := by ring
    _ = h := by rw [hs, one_mul]

/-- The exact range of the primitive on products of commutators.
The bound is the number of coordinates, including the case of no coordinates. -/
theorem hermitian_iff [Fintype ι] (surj : Function.Surjective c.x)
    {e z : W} (unitPair : f.pair e z = 1) {h : R} (half : h + h = 1)
    (H : Matrix ι ι R) :
    Hᴴ = H ↔ ∃ l : List (U × U), l.length = Fintype.card ι ∧
      c.x (word l) = 0 ∧ c.b (word l) = H := by
  constructor
  · intro hH
    obtain ⟨l,hl,bl⟩ := c.realize_sum surj unitPair (h • H)
    refine ⟨l,hl,c.x_word l,?_⟩
    rw [bl, Matrix.conjTranspose_smul, hH, half_fixed half, ← add_smul, half, one_smul]
  · rintro ⟨l,_,_,rfl⟩
    exact c.b_word_hermitian l

/-- Every old cocycle value is fixed while the primitive moves
by an arbitrary Hermitian matrix. -/
theorem translate [Fintype ι] (surj : Function.Surjective c.x)
    {e z : W} (unitPair : f.pair e z = 1) {h : R} (half : h + h = 1)
    (u : U) (H : Matrix ι ι R) (hH : Hᴴ = H) :
    ∃ l : List (U × U), l.length = Fintype.card ι ∧
      c.x (word l * u) = c.x u ∧ c.b (word l * u) = c.b u + H := by
  obtain ⟨l,hl,hx,hb⟩ := (c.hermitian_iff surj unitPair half H).mp hH
  exact ⟨l, hl, by rw [c.x_mul, hx, zero_add], by rw [c.b_translate, hb, add_comm]⟩

end Cochain

section Lifting

/-- The nilpotent-ideal form of Nakayama needed at finite precision.
The module need not be free or finitely generated. -/
theorem nilpotent_lift {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (N : Submodule A M) {I : Ideal A} {n : ℕ} (nil : I ^ n = 0)
    (res : N ⊔ I • (⊤ : Submodule A M) = ⊤) : N = ⊤ := by
  have level (k : ℕ) : N ⊔ I ^ k • (⊤ : Submodule A M) = ⊤ := by
    induction k with
    | zero => rw [pow_zero, one_smul, sup_top_eq]
    | succ k ih =>
      calc
        N ⊔ I ^ (k+1) • (⊤ : Submodule A M) =
            (N ⊔ I ^ k • N) ⊔ I ^ (k+1) • (⊤ : Submodule A M) := by
              rw [sup_eq_left.mpr (Submodule.smul_le_right (I := I ^ k) (N := N))]
        _ = N ⊔ I ^ k • (N ⊔ I • (⊤ : Submodule A M)) := by
              rw [pow_succ, Submodule.mul_smul, Submodule.smul_sup, sup_assoc]
        _ = ⊤ := by rw [res, ih]
  have hn := level n
  rw [nil, Ideal.zero_eq_bot, Submodule.bot_smul, sup_bot_eq] at hn
  exact hn

namespace Cochain
variable {f} (c : Cochain f U ι)

/-- The joint image is an additive subgroup. Stability under scalars
is the extra input supplied by the action of the old inertia groups. -/
def image (stable : ∀ (r : R) (u : U), ∃ v : U, c.x v = r • c.x u) :
    Submodule R (ι → W) where
  carrier := Set.range c.x
  zero_mem' := ⟨1,c.x_one⟩
  add_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u*v,c.x_mul u v⟩
  smul_mem' := by
    rintro r _ ⟨u,rfl⟩
    exact stable r u

/-- Joint residual surjectivity suffices. In the residual hypothesis
the error may be a sum of arbitrary multiples by elements of I. -/
theorem lift_joint (stable : ∀ (r : R) (u : U), ∃ v : U, c.x v = r • c.x u)
    {I : Ideal R} {n : ℕ} (nil : I ^ n = 0)
    (res : ∀ y : ι → W, ∃ u : U, y - c.x u ∈ I • (⊤ : Submodule R (ι → W))) :
    Function.Surjective c.x := by
  have h : c.image stable ⊔ I • (⊤ : Submodule R (ι → W)) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨u,hu⟩ := res y
    exact Submodule.mem_sup.mpr ⟨c.x u, ⟨u,rfl⟩, y - c.x u, hu, by abel⟩
  have ht := nilpotent_lift _ nil h
  intro y
  change y ∈ c.image stable
  rw [ht]
  exact Submodule.mem_top

end Cochain
end Lifting

section Residue
variable {K : Type*} [Field K]

/-- Two elementary unipotents suffice for the residual image argument. -/
def upper (x : ι → K × K) : ι → K × K := fun i => ((x i).1 + (x i).2, (x i).2)
def lower (x : ι → K × K) : ι → K × K := fun i => ((x i).1, (x i).2 + (x i).1)

private def first : (ι → K × K) →ₗ[K] (ι → K) where
  toFun v i := (v i).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dual_expansion [Fintype ι] [DecidableEq ι]
    (φ : (ι → K) →ₗ[K] K) (v : ι → K) :
    φ v = ∑ i, φ (Pi.single i 1) * v i := by
  calc
    φ v = φ (∑ i, Pi.single i (v i)) := congrArg φ (Finset.univ_sum_single v).symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have he : (Pi.single i (v i) : ι → K) = v i • (Pi.single i 1 : ι → K) := by
        funext j
        by_cases h : j = i <;> simp [Pi.single_apply, h]
      rw [he, map_smul, smul_eq_mul, mul_comm]

/-- There is no proper stable subspace of copies of the standard plane
unless a nonzero scalar combination of its coordinates vanishes. -/
theorem residual_full [Fintype ι] (V : Submodule K (ι → K × K))
    (up : ∀ v ∈ V, upper v ∈ V) (lo : ∀ v ∈ V, lower v ∈ V)
    (indep : ∀ a : ι → K, (∀ v ∈ V, ∑ i, a i • v i = 0) → a = 0) :
    V = ⊤ := by
  classical
  have top : V.map first = ⊤ := by
    by_contra h
    obtain ⟨φ,hn,hker⟩ := (V.map first).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
    let a : ι → K := fun i => φ (Pi.single i 1)
    have hφ (v : ι → K × K) (hv : v ∈ V) : φ (first v) = 0 :=
      LinearMap.mem_ker.mp (hker (Submodule.mem_map.mpr ⟨v,hv,rfl⟩))
    have az : a = 0 := by
      apply indep
      intro v hv
      apply Prod.ext
      · rw [Prod.fst_sum]
        exact (dual_expansion φ (first v)).symm.trans (hφ v hv)
      · rw [Prod.snd_sum]
        have h' : φ (fun i => (v i).2) = 0 := by
          have hh : (fun i => (v i).2) = first (upper v) - first v := by
            funext i
            simp [upper, first]
          rw [hh, map_sub, hφ (upper v) (up v hv), hφ v hv, sub_zero]
        exact (dual_expansion φ _).symm.trans h'
    apply hn
    apply LinearMap.ext
    intro v
    rw [dual_expansion φ]
    change ∑ i, a i * v i = 0
    simp [az]
  have snd (w : ι → K) : (fun i => (0,w i)) ∈ V := by
    obtain ⟨v,hv,hv'⟩ := Submodule.mem_map.mp (show w ∈ V.map first by rw [top]; exact Submodule.mem_top)
    have hh : (fun i => (0,w i)) = lower v - v := by
      rw [← hv']
      funext i
      apply Prod.ext <;> simp [lower, first]
    rw [hh]
    exact V.sub_mem (lo v hv) hv
  apply top_unique
  intro v _
  have h0 := snd (fun i => (v i).1)
  have h1 := snd (fun i => (v i).2)
  have h2 := V.add_mem (V.sub_mem (up _ h0) h0) h1
  simpa [upper, Pi.add_def, Pi.sub_def, Prod.mk_sub_mk, Prod.mk_add_mk] using h2

end Residue

namespace Cochain

variable {f} (c : Cochain f U ι) {K : Type*} [Field K] [Fintype ι]

/-- From residual independence to arbitrary Hermitian shifts. Here ρ
reduces all coordinates modulo the nilpotent ideal I. The residual action
needs only stability under the two indicated shears. Independence is the
absence of a linear relation on the restricted residual cocycles. -/
theorem translate_from_residue
    (stable : ∀ (r : R) (u : U), ∃ v : U, c.x v = r • c.x u)
    {I : Ideal R} {n : ℕ} (nil : I ^ n = 0)
    {π : R →+* K} [RingHomSurjective π]
    (ρ : (ι → W) →ₛₗ[π] (ι → K × K))
    (ker : LinearMap.ker ρ ≤ I • (⊤ : Submodule R (ι → W)))
    (up : ∀ u : U, ∃ v : U, ρ (c.x v) = upper (ρ (c.x u)))
    (lo : ∀ u : U, ∃ v : U, ρ (c.x v) = lower (ρ (c.x u)))
    (indep : ∀ a : ι → K, (∀ u : U, ∑ i, a i • ρ (c.x u) i = 0) → a = 0)
    {e z : W} (unitPair : f.pair e z = 1) {h : R} (half : h + h = 1)
    (u : U) (H : Matrix ι ι R) (hH : Hᴴ = H) :
    ∃ l : List (U × U), l.length = Fintype.card ι ∧
      c.x (word l * u) = c.x u ∧ c.b (word l * u) = c.b u + H := by
  let V := (c.image stable).map ρ
  have mem (w : ι → K × K) : w ∈ V ↔ ∃ v : U, ρ (c.x v) = w := by
    constructor
    · intro hw
      obtain ⟨_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_map.mp hw
      exact ⟨v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact Submodule.mem_map.mpr ⟨c.x v, ⟨v,rfl⟩,rfl⟩
  have full : V = ⊤ := by
    apply residual_full
    · intro w hw
      obtain ⟨v,rfl⟩ := (mem _).mp hw
      exact (mem _).mpr (up v)
    · intro w hw
      obtain ⟨v,rfl⟩ := (mem _).mp hw
      exact (mem _).mpr (lo v)
    · intro a ha
      exact indep a fun v => ha _ ((mem _).mpr ⟨v,rfl⟩)
  apply c.translate _ unitPair half u H hH
  apply c.lift_joint stable nil
  intro y
  obtain ⟨v,hv⟩ := (mem (ρ y)).mp (by rw [full]; exact Submodule.mem_top)
  exact ⟨v, ker (LinearMap.mem_ker.mpr (by rw [map_sub, hv, sub_self]))⟩

end Cochain

section Restriction

variable {Γ K : Type*} [Group Γ] [Field K] [Fintype ι]

/-- Weighted sum of the residual coordinates. -/
def combine (a : ι → K) (X : Γ → ι → K × K) (g : Γ) : K × K :=
  ∑ i, a i • X g i

/-- A direct cocycle proof of the central-element argument. If s is
central modulo the subgroup and acts as -1, a relation on that subgroup
would give a global coboundary. The formula gives the primitive explicitly. -/
theorem restrict_independent
    (inc : U →* Γ) (act : Γ → (K × K) →ₗ[K] K × K)
    (X : Γ → ι → K × K)
    (cocycle : ∀ g h i, X (g*h) i = X g i + act g (X h i))
    (trivial : ∀ u y, act (inc u) y = y)
    (s : Γ) (central : ∀ g, ∃ u : U, s * g = inc u * (g * s))
    (minus : ∀ y, act s y = -y) {t : K} (half : t + t = 1)
    (indep : ∀ a : ι → K, (∃ w : K × K, ∀ g : Γ,
      combine a X g = act g w - w) → a = 0)
    (a : ι → K) (rel : ∀ u : U, combine a X (inc u) = 0) : a = 0 := by
  let Y := combine a X
  have y_mul (g h : Γ) : Y (g * h) = Y g + act g (Y h) := by
    simp only [Y, combine, cocycle, smul_add, Finset.sum_add_distrib, map_sum, map_smul]
  apply indep a
  refine ⟨-(t • Y s), ?_⟩
  intro g
  obtain ⟨u,hu⟩ := central g
  have h := congrArg Y hu
  rw [y_mul, minus, y_mul, show Y (inc u) = 0 from rel u, zero_add, trivial, y_mul] at h
  have hd : Y g + Y g = Y s - act g (Y s) := by
    have hs : Y s = Y g + act g (Y s) + Y g := by rw [← h]; abel
    apply eq_sub_iff_add_eq.mpr
    exact (show Y g + Y g + act g (Y s) = Y g + act g (Y s) + Y g by abel).trans hs.symm
  change Y g = _
  calc
    Y g = (t+t) • Y g := by rw [half, one_smul]
    _ = t • (Y g + Y g) := by rw [add_smul, smul_add]
    _ = act g (-(t • Y s)) - -(t • Y s) := by
      rw [hd, smul_sub, map_neg, map_smul]
      abel

end Restriction

namespace Cochain

variable {f} (c : Cochain f U ι)
variable {Γ D A : Type*} [Group Γ] [Group D] [CommGroup A]

/-- The commutator word fixes any abelian quotient of the kernel. -/
theorem word_abelian (χ : U →* A) (l : List (U × U)) : χ (word l) = 1 := by
  induction l with
  | nil => exact map_one χ
  | cons a l ih =>
    rcases a with ⟨u,v⟩
    rw [word, map_mul, ih, mul_one]
    simp [bracket, mul_comm, mul_assoc, mul_left_comm]

/-- Corrected value on an ambient group. The correction may depend
arbitrarily on the old linear action and the old cocycle values. -/
def corrected (L : Γ →* D) (X : Γ → ι → W) (B : Γ → Matrix ι ι R)
    (corr : D → (ι → W) → Matrix ι ι R) (g : Γ) :=
  B g - corr (L g) (X g)

/-- Transport to a Frobenius coset. The coordinate formulas are only
required for left multiplication by the common kernel. The same word
works for every g and preserves the prescribed abelian values. -/
theorem translate_corrected [Fintype ι] (surj : Function.Surjective c.x)
    {e z : W} (unitPair : f.pair e z = 1) {h : R} (half : h + h = 1)
    (inc : U →* Γ) (L : Γ →* D) (triv : ∀ u, L (inc u) = 1)
    (χ : Γ →* A) (X : Γ → ι → W) (B : Γ → Matrix ι ι R)
    (covX : ∀ u g, X (inc u * g) = c.x u + X g)
    (covB : ∀ u g i j, B (inc u * g) i j =
      c.b u i j + B g i j - f.pair (c.x u i) (X g j))
    (H : Matrix ι ι R) (hH : Hᴴ = H) :
    ∃ l : List (U × U), l.length = Fintype.card ι ∧
      ∀ g : Γ, let g' := inc (word l) * g
               L g' = L g ∧ χ g' = χ g ∧ X g' = X g ∧
               ∀ corr, corrected L X B corr g' = corrected L X B corr g + H := by
  obtain ⟨l,hl,hx,hb⟩ := (c.hermitian_iff surj unitPair half H).mp hH
  refine ⟨l,hl,?_⟩
  intro g
  dsimp only
  have hL : L (inc (word l) * g) = L g := by rw [map_mul, triv, one_mul]
  have hχ : χ (inc (word l)) = 1 := word_abelian (χ.comp inc) l
  have hX : X (inc (word l) * g) = X g := by rw [covX,hx,zero_add]
  have hB : B (inc (word l) * g) = H + B g := by
    ext i j
    rw [covB,hx,hb,Pi.zero_apply, f.zero_left, sub_zero, Matrix.add_apply]
  refine ⟨hL, by rw [map_mul,hχ,one_mul], hX, ?_⟩
  intro corr
  unfold corrected
  rw [hB,hL,hX]
  abel

end Cochain

end Selmer.Translation

#print axioms Selmer.Translation.plane_unit
#print axioms Selmer.Translation.Cochain.b_bracket
#print axioms Selmer.Translation.Cochain.hermitian_iff
#print axioms Selmer.Translation.Cochain.translate_from_residue

#print axioms Selmer.Translation.restrict_independent
#print axioms Selmer.Translation.Cochain.translate_corrected
