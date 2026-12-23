import MRField.Release.Selmer.Reduction
import MRField.Release.Selmer.Normalize
import MRField.Release.Selmer.FibreCup

/-!
# Reading the connecting product in the normalized matrix

We work with an explicit chain map out of the square two-term model.
We allow changes of representatives by boundaries and by first order terms.
Only the two tested columns need be cycles after reduction.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Comparison
open Matrix
open scoped Selmer.Pairing

variable {E ι C₀ C₁ C₂ C₃ : Type*} [CommRing E] [StarRing E]
  [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂] [AddCommGroup C₃]
  [Module E C₀] [Module E C₁] [Module E C₂] [Module E C₃]

structure Cups (δ : C₁ →ₗ[E] C₂) where
  P : C₂ →+ C₁ →+ E
  Q : C₁ →+ C₂ →+ E
  pL : ∀ (s : E) x y, P (s • x) y = s * P x y
  pR : ∀ (s : E) x y, P x (s • y) = star s * P x y
  qL : ∀ (s : E) x y, Q (s • x) y = s * Q x y
  qR : ∀ (s : E) x y, Q x (s • y) = star s * Q x y
  chain : ∀ x y, P (δ x) y = Q x (δ y)

variable {d : C₀ →ₗ[E] C₁} {δ : C₁ →ₗ[E] C₂} {g : C₂ →ₗ[E] C₃}

/-- Pull back the actual traced scalar fibre products. The chain identity
follows from Leibniz on all triples, without requiring either to be closed. -/
def Cups.ofFibre (F : FibreCup.Data E) (a : C₁ →+ F.One) (b : C₂ →+ F.Two)
    (comm : ∀ x, F.d (a x) = b (δ x))
    (pL : ∀ (s : E) x y, F.P21 (b (s • x)) (a y) = s * F.P21 (b x) (a y))
    (pR : ∀ (s : E) x y, F.P21 (b x) (a (s • y)) = star s * F.P21 (b x) (a y))
    (qL : ∀ (s : E) x y, F.P12 (a (s • x)) (b y) = s * F.P12 (a x) (b y))
    (qR : ∀ (s : E) x y, F.P12 (a x) (b (s • y)) = star s * F.P12 (a x) (b y)) :
    Cups δ where
  P := AddMonoidHom.mk' (fun x => (F.P21 (b x)).comp a)
    (by intros; ext; simp)
  Q := AddMonoidHom.mk' (fun x => (F.P12 (a x)).comp b)
    (by intros; ext; simp)
  pL := pL
  pR := pR
  qL := qL
  qR := qR
  chain x y := by
    change F.P21 (b (δ x)) (a y) = F.P12 (a x) (b (δ y))
    rw [← comm, ← comm, F.chain]

variable [Fintype ι]

/-- Column form of a chain map in the original, possibly non-dual bases. -/
structure Frame (δ : C₁ →ₗ[E] C₂) (M : Matrix ι ι E) where
  X : ι → C₁
  Y : ι → C₂
  columns : ∀ i, δ (X i) = ∑ l, M l i • Y l

namespace Frame
variable {M : Matrix ι ι E}

omit [StarRing E] in
private theorem expand [DecidableEq ι] (v : ι → E) :
    v = ∑ l, v l • (Pi.single l 1 : ι → E) := by
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

def ofContraction [DecidableEq ι]
    (T : Reduction.Contraction d δ g (Reduction.action M)) : Frame δ M where
  X i := T.i₁ (Pi.single i 1)
  Y i := T.i₂ (Pi.single i 1)
  columns i := by
    have hi : δ (T.i₁ (Pi.single i 1)) = T.i₂ (M.mulVec (Pi.single i 1)) :=
      LinearMap.congr_fun T.incl _
    rw [hi, expand (M.mulVec _), map_sum]
    simp [Matrix.mulVec_single_one]


variable (F : Frame δ M) (B : Cups δ)

def A : Matrix ι ι E := .of fun j i => B.P (F.Y i) (F.X j)
def Q : Matrix ι ι E := .of fun j i => B.Q (F.X i) (F.Y j)

theorem left_entry (i j : ι) :
    (F.A B * M) j i = B.P (δ (F.X i)) (F.X j) := by
  change _ = B.P.flip (F.X j) (δ (F.X i))
  rw [F.columns, map_sum, Matrix.mul_apply]
  simp only [AddMonoidHom.flip_apply]
  simp only [A, Matrix.of_apply, B.pL, mul_comm]

theorem right_entry (i j : ι) :
    (Mᴴ * F.Q B) j i = B.Q (F.X i) (δ (F.X j)) := by
  rw [F.columns, map_sum, Matrix.mul_apply]
  simp only [Q, Matrix.of_apply, B.qR, Matrix.conjTranspose_apply]

theorem chain : F.A B * M = Mᴴ * F.Q B := by
  apply Matrix.ext
  intro j i
  rw [left_entry, right_entry, B.chain]

def matrix (t : E) : Matrix ι ι E := Pairing.projection t (F.A B) (F.Q B) * M


theorem normalized [DecidableEq ι] {I : Ideal E} {n : ℕ} {t : E} (ht : t + t = 1)
    (hI : I ^ n = ⊥)
    (hr : IsUnit ((Pairing.projection t (F.A B) (F.Q B)).map (Ideal.Quotient.mk I)))
    (hm : M.map (Ideal.Quotient.mk I) = 0) :
    Normalize.Normalized I t (F.A B) (F.Q B) M
      (Pairing.projection t (F.A B) (F.Q B)) (F.matrix B t) :=
  Normalize.normalize ht (F.chain B) hI hr hm

theorem entry (t : E) (i j : ι) :
    F.matrix B t j i =
      t * (B.P (δ (F.X i)) (F.X j) - star (B.P (δ (F.X j)) (F.X i))) := by
  have ht : (F.Q B)ᴴ * M = (F.A B * M)ᴴ := by
    rw [F.chain, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [matrix, Pairing.projection, Matrix.smul_mul, sub_mul, ht, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.conjTranspose_apply, left_entry, left_entry, smul_eq_mul]
end Frame


section Variation
open DualNumber TrivSqZeroExt
variable {R : Type*} [CommRing R] [StarRing R]
  [Module R[ε] C₀] [Module R[ε] C₁] [Module R[ε] C₂]
  {d₀ : C₀ →ₗ[R[ε]] C₁} {D : C₁ →ₗ[R[ε]] C₂}
  {N : Matrix ι ι R[ε]}

/-- Equality of classes modulo ε, written with explicit lifts. -/
def Same (d₀ : C₀ →ₗ[R[ε]] C₁) (x a : C₁) : Prop :=
  ∃ b e, a = x + d₀ b + (ε : R[ε]) • e

def Closed (D : C₁ →ₗ[R[ε]] C₂) (x : C₁) : Prop :=
  ∃ z, D x = (ε : R[ε]) • z

variable (B : Cups D) {x y a b : C₁}

omit [StarRing R] in
theorem Same.closed (zero : D ∘ₗ d₀ = 0) (h : Same d₀ x a)
    (hx : Closed D x) : Closed D a := by
  obtain ⟨v,w,rfl⟩ := h
  obtain ⟨z,hz⟩ := hx
  have h0 : D (d₀ v) = 0 := LinearMap.congr_fun zero v
  exact ⟨z + D w, by rw [map_add, map_add, h0, add_zero, hz, map_smul, smul_add]⟩


theorem same_left (zero : D ∘ₗ d₀ = 0) (h : Same d₀ x a) (hy : Closed D y) :
    B.P (D a) y = B.P (D x) y := by
  obtain ⟨v,w,rfl⟩ := h
  obtain ⟨z,hz⟩ := hy
  have h0 : D (d₀ v) = 0 := LinearMap.congr_fun zero v
  rw [map_add D, map_add D, h0, add_zero, map_add, AddMonoidHom.add_apply,
    B.chain ((ε : R[ε]) • w), hz, B.qL, B.qR, Pairing.star_eps, ← mul_assoc]
  simp [DualNumber.eps_mul_eps]

theorem same_right (zero : D ∘ₗ d₀ = 0) (h : Same d₀ y b) (hx : Closed D x) :
    B.P (D x) b = B.P (D x) y := by
  obtain ⟨v,w,rfl⟩ := h
  obtain ⟨z,hz⟩ := hx
  have h0 : D (d₀ v) = 0 := LinearMap.congr_fun zero v
  rw [map_add, map_add, B.chain x (d₀ v), h0, map_zero, add_zero, hz,
    B.pR, B.pL _ _ w, Pairing.star_eps, ← mul_assoc]
  simp [DualNumber.eps_mul_eps]

theorem same_product (zero : D ∘ₗ d₀ = 0) (ha : Same d₀ x a) (hb : Same d₀ y b)
    (hx : Closed D x) (hy : Closed D y) :
    B.P (D a) b = B.P (D x) y := by
  rw [same_left B zero ha (hb.closed zero hy), same_right B zero hb hx]


namespace Frame
variable (F : Frame D N)
omit [StarRing R] in
theorem closed {i : ι} (hi : ∀ j, (N j i).fst = 0) : Closed D (F.X i) := by
  refine ⟨∑ j, (inl (N j i).snd : R[ε]) • F.Y j, ?_⟩
  rw [F.columns, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  have he : N j i = ε * (inl (N j i).snd : R[ε]) := by
    apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul, hi]
  exact congrArg (· • F.Y j) he

theorem read (t : R[ε]) (zero : D ∘ₗ d₀ = 0) {i j : ι}
    (hi : ∀ l, (N l i).fst = 0) (hj : ∀ l, (N l j).fst = 0)
    (ha : Same d₀ (F.X i) a) (hb : Same d₀ (F.X j) b) :
    (F.matrix B t j i).fst = 0 ∧
    (F.matrix B t j i).snd = t.fst * ((B.P (D a) b).snd + star (B.P (D b) a).snd) := by
  have hx := F.closed hi
  have hy := F.closed hj
  rw [same_product B zero ha hb hx hy, same_product B zero hb ha hy hx, F.entry]
  obtain ⟨v,hv⟩ := hx
  obtain ⟨w,hw⟩ := hy
  rw [hv, hw, B.pL, B.pL]
  simp [DualNumber.snd_mul]

end Frame
end Variation
end Selmer.Comparison
#print axioms Selmer.Comparison.Cups.ofFibre
#print axioms Selmer.Comparison.Frame.normalized
#print axioms Selmer.Comparison.Frame.read

