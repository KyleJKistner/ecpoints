import Selmer.Translation
import Selmer.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Mathematical tests on the hypotheses. The group below supplies an actual
noncommuting model, with two independent coordinates, on which the
diagonal translation formula must give -2. It is not a Galois realization.
-/
set_option autoImplicit false
namespace Selmer.Stress
open Selmer.Translation
open Matrix
structure Model (K : Type*) where
  x : K
  y : K
  z : K

variable {K : Type*} [CommRing K]
instance : Mul (Model K) where
  mul a b := ⟨a.x+b.x, a.y+b.y, a.z+b.z-a.x*b.y+a.y*b.x⟩
instance : One (Model K) := ⟨⟨0,0,0⟩⟩
instance : Inv (Model K) := ⟨fun a => ⟨-a.x,-a.y,-a.z⟩⟩

omit [CommRing K] in
lemma eq3 {a b : Model K} (x : a.x = b.x) (y : a.y = b.y) (z : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

lemma prod (a b : Model K) :
    a*b = ⟨a.x+b.x, a.y+b.y, a.z+b.z-a.x*b.y+a.y*b.x⟩ := rfl
lemma ident : (1 : Model K) = ⟨0,0,0⟩ := rfl
lemma neg (a : Model K) : a⁻¹ = ⟨-a.x,-a.y,-a.z⟩ := rfl

instance : Group (Model K) where
  one_mul a := by apply eq3 <;> simp only [prod, ident] <;> ring
  mul_one a := by apply eq3 <;> simp only [prod, ident] <;> ring
  inv_mul_cancel a := by apply eq3 <;> simp only [prod, ident, neg] <;> ring
  mul_assoc a b c := by apply eq3 <;> simp only [prod] <;> ring

variable [StarRing K] [TrivialStar K]

def model (K : Type*) [CommRing K] [StarRing K] [TrivialStar K] :
    Cochain (plane K) (Model K) Unit where
  x a _ := (a.x, a.y)
  b a := Matrix.of fun _ _ => a.z
  x_mul _ _ := rfl
  b_mul a b _ _ := by
    change a.z+b.z-a.x*b.y+a.y*b.x = a.z+b.z - (a.x*star b.y-a.y*star b.x)
    rw [star_trivial, star_trivial]
    ring

theorem model_surj : Function.Surjective (model K).x := by
  intro v
  refine ⟨⟨(v ()).1, (v ()).2, 0⟩, ?_⟩
  funext i
  cases i
  rfl

theorem forced_diagonal :
    (model K).b (bracket ⟨1,0,0⟩ ⟨0,1,0⟩) () () = -(2:K) := by
  rw [Cochain.b_bracket]
  change -(plane K).pair (1,0) (0,1) - star ((plane K).pair (1,0) (0,1)) = _
  rw [plane_unit, star_one]
  ring

/-- In characteristic two with trivial involution, every possible
commutator word gives zero on every diagonal, despite surjectivity. -/
theorem no_diagonal {U ι W : Type*} [Group U] [AddCommGroup W] [Module K W]
    {f : Form K W} (c : Cochain f U ι) (two : (2:K) = 0)
    (l : List (U × U)) (i : ι) : c.b (word l) i i = 0 := by
  induction l with
  | nil => simp [word]
  | cons x l ih =>
    rcases x with ⟨u,v⟩
    rw [c.b_cons, Matrix.add_apply, c.b_bracket, ih, star_trivial,
      add_zero, sub_eq_add_neg, ← two_mul, two, zero_mul]

/-- The model realizes an arbitrary one-by-one target in odd characteristic. -/
theorem every_diagonal (t : K) (half : t+t=1) (x : K) :
    ∃ l : List (Model K × Model K), l.length = 1 ∧
      (model K).x (word l) = 0 ∧ (model K).b (word l) () () = x := by
  let M : Matrix Unit Unit K := Matrix.of fun _ _ => x
  have symm : Mᴴ = M := by ext; simp [M]
  obtain ⟨l,hl,hx,hb⟩ :=
    ((model K).hermitian_iff model_surj (plane_unit (R := K)) half M).mp symm
  exact ⟨l, by simpa using hl, hx, by rw [hb]; rfl⟩

/-- Nonvanishing alone does not imply the one-dimensional jump.
The diagonal localization (id,id) has both kernels equal to zero. -/
theorem nonzero_insufficient :
    ∃ u t : ℚ →ₗ[ℚ] ℚ, (∃ x, u x ≠ 0 ∨ t x ≠ 0) ∧
      (∃ y, u y * t y ≠ 0) ∧
      Module.finrank ℚ (LinearMap.ker t) = Module.finrank ℚ (LinearMap.ker u) :=
  ⟨LinearMap.id, LinearMap.id, ⟨1, Or.inl one_ne_zero⟩,
   ⟨1, by simp⟩, rfl⟩

end Selmer.Stress
#print axioms Selmer.Stress.forced_diagonal
#print axioms Selmer.Stress.no_diagonal
#print axioms Selmer.Stress.every_diagonal
#print axioms Selmer.Stress.nonzero_insufficient
