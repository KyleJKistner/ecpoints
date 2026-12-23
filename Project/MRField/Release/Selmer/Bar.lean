import MRField.Release.Selmer.Boundary
import Mathlib.Algebra.Star.Pi

/-!
# Inhomogeneous cochains in low degree

Pointwise differential, cup and homotopy calculations for a left group
action preserving a skew sesquilinear form up to a multiplier. The formulas
are valid for arbitrary cochains. Precomposition with a group homomorphism
restricts them to a subgroup or inflates them from a quotient. Their use
on continuous cochains requires continuity of the coefficient operations
and the group maps.
-/
set_option autoImplicit false
namespace Selmer.Bar

variable {R W Γ : Type*} [CommRing R] [StarRing R] [AddCommGroup W]
  [Module R W] [Group Γ] (f : Translation.Form R W) (L : Γ →* Module.End R W)
  (χ : Γ →* R)

def d0 (x : W) (g : Γ) : W := L g x - x

def d1 (a : Γ → W) (g h : Γ) : W := L g (a h) - a (g*h) + a g

def d2 (z : Γ → Γ → W) (g h k : Γ) : W :=
  L g (z h k) - z (g*h) k + z g (h*k) - z g h

def s1 (a : Γ → R) (g h : Γ) : R := χ g * a h - a (g*h) + a g

def s2 (z : Γ → Γ → R) := Boundary.d₂ χ z

def cup01 (_L : Γ →* Module.End R W) (x : W) (a : Γ → W) (g : Γ) := f.pair x (a g)
def cup10 (a : Γ → W) (x : W) (g : Γ) := f.pair (a g) (L g x)
def cup02 (_L : Γ →* Module.End R W) (x : W) (z : Γ → Γ → W) (g h : Γ) := f.pair x (z g h)
def cup11 (a b : Γ → W) (g h : Γ) := f.pair (a g) (L g (b h))
def cup20 (z : Γ → Γ → W) (x : W) (g h : Γ) := f.pair (z g h) (L (g*h) x)
def cup21 (z : Γ → Γ → W) (a : Γ → W) (g h k : Γ) := f.pair (z g h) (L (g*h) (a k))
def cup12 (a : Γ → W) (z : Γ → Γ → W) (g h k : Γ) := f.pair (a g) (L g (z h k))

theorem star_pair (x y : W) : star (f.pair x y) = - f.pair y x := by
  rw [f.skew x y, neg_neg]

theorem add_right (x y z : W) :
    f.pair x (y+z) = f.pair x y + f.pair x z := by
  rw [f.skew (y+z) x, f.add, star_add, neg_add, star_pair, star_pair, neg_neg, neg_neg]

theorem sub_left (x y z : W) :
    f.pair (x-y) z = f.pair x z - f.pair y z := by
  rw [eq_sub_iff_add_eq, ← f.add, sub_add_cancel]

theorem sub_right (x y z : W) :
    f.pair x (y-z) = f.pair x y - f.pair x z := by
  rw [eq_sub_iff_add_eq, ← add_right, sub_add_cancel]

omit [StarRing R] in
theorem d1_d0 (x : W) : d1 L (d0 L x) = 0 := by
  funext g h
  simp only [d1, d0, map_mul, Module.End.mul_apply, map_sub, Pi.zero_apply]
  abel

omit [StarRing R] in
theorem d2_d1 (a : Γ → W) : d2 L (d1 L a) = 0 := by
  funext g h k
  simp only [d2, d1, map_mul, Module.End.mul_apply, map_sub, map_add, mul_assoc, Pi.zero_apply]
  abel


variable (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
include sim

theorem leibniz01 (x : W) (a : Γ → W) :
    s1 χ (cup01 f L x a) = cup11 f L (d0 L x) a + cup02 f L x (d1 L a) := by
  funext g h
  simp only [s1, cup01, cup11, cup02, d0, d1, Pi.add_apply, map_sub, map_add,
    f.add, sub_left, add_right, sub_right, sim]
  abel

theorem leibniz10 (a : Γ → W) (x : W) :
    s1 χ (cup10 f L a x) = cup20 f L (d1 L a) x - cup11 f L a (d0 L x) := by
  funext g h
  simp only [s1, cup10, cup20, cup11, d0, d1, Pi.sub_apply, map_mul, Module.End.mul_apply,
    map_sub, f.add, sub_left, sub_right, sim]
  abel

theorem leibniz11 (a b : Γ → W) :
    s2 χ (cup11 f L a b) =
      cup21 f L (d1 L a) b - cup12 f L a (d1 L b) := by
  funext g h k
  simp only [s2, Boundary.d₂, cup11, cup21, cup12, d1, Pi.sub_apply, map_mul,
    Module.End.mul_apply, map_sub, map_add, f.add, sub_left, add_right, sub_right, sim]
  abel


omit sim

/-- The ordinary cup-one homotopy in the degrees needed for the
transpose pairing on the fibre. In bidegrees (0,j) take zero. -/
def H11 (a b : Γ → W) (g : Γ) := - f.pair (a g) (b g)
def H12 (a : Γ → W) (z : Γ → Γ → W) (g h : Γ) := - f.pair (a (g*h)) (z g h)
def H13 (a : Γ → W) (z : Γ → Γ → Γ → W) (g h k : Γ) :=
  - f.pair (a (g*h*k)) (z g h k)
def H21 (z : Γ → Γ → W) (a : Γ → W) (g h : Γ) :=
  f.pair (z g h) (L g (a h) + a g)
def H22 (z w : Γ → Γ → W) (g h k : Γ) :=
  f.pair (z g (h*k)) (L g (w h k)) - f.pair (z (g*h) k) (w g h)

theorem local_flip02 (x : W) (z : Γ → Γ → W) :
    cup02 f L x z + star (cup20 f L z x) = H12 f (d0 L x) z := by
  funext g h
  change f.pair x (z g h) + star (f.pair (z g h) (L (g*h) x)) =
    - f.pair (L (g*h) x - x) (z g h)
  rw [star_pair, sub_left]
  abel

include sim in
theorem local_flip11 (a b : Γ → W) :
    cup11 f L a b - star (cup11 f L b a) =
      s1 χ (H11 f a b) + H21 f L (d1 L a) b - H12 f a (d1 L b) := by
  funext g h
  change f.pair (a g) (L g (b h)) - star (f.pair (b g) (L g (a h))) =
    s1 χ (H11 f a b) g h + H21 f L (d1 L a) b g h - H12 f a (d1 L b) g h
  simp only [s1, H11, H21, H12, d1, star_pair, f.add, sub_left, add_right,
    sub_right, sim, mul_neg]
  abel

include sim in
theorem global_flip (a : Γ → W) (z : Γ → Γ → W) :
    cup12 f L a z + star (cup21 f L z a) =
      s2 χ (H12 f a z) + H22 f L (d1 L a) z - H13 f a (d2 L z) := by
  funext g h k
  change f.pair (a g) (L g (z h k)) + star (f.pair (z g h) (L (g*h) (a k))) =
    s2 χ (H12 f a z) g h k + H22 f L (d1 L a) z g h k - H13 f a (d2 L z) g h k
  simp only [s2, Boundary.d₂, H12, H22, H13, d1, d2, star_pair,
    f.add, sub_left, add_right, sub_right, sim, mul_neg, mul_assoc]
  abel


include sim in
/-- Transposition on ordinary cycles is a boundary before taking the trace. -/
theorem global_cycle (a : Γ → W) (z : Γ → Γ → W)
    (ha : d1 L a = 0) (hz : d2 L z = 0) :
    cup12 f L a z + star (cup21 f L z a) = s2 χ (H12 f a z) := by
  rw [global_flip f L χ sim, ha, hz]
  have h22 : H22 f L 0 z = 0 := by funext g h k; simp [H22]
  have h13 : H13 f a 0 = 0 := by funext g h k; simp [H13]
  rw [h22, h13, add_zero, sub_zero]

include sim in
/-- The local part of the transposition, including the shifted
coboundary and the residual homotopy on the positive inputs. -/
theorem local_cycle (a b : Γ → W) (z w : Γ → Γ → W) (x : W) (k : Γ → W)
    (ha : d1 L a = 0) (hx : d0 L x = a - b) (hk : d1 L k = z - w) :
    cup02 f L x z - cup11 f L b k + star (cup11 f L k a + cup20 f L w x) =
      H12 f a z - s1 χ (H11 f a k - cup01 f L x k) - H12 f b w := by
  have exchange : cup02 f L x z - cup11 f L b k =
      cup02 f L x w - cup11 f L a k + s1 χ (cup01 f L x k) := by
    rw [leibniz01 f L χ sim, hx, hk]
    funext g h
    simp only [cup02, cup11, Pi.sub_apply, Pi.add_apply, sub_left, sub_right]
    abel
  rw [exchange, star_add]
  calc
    _ = (cup02 f L x w + star (cup20 f L w x))
          - (cup11 f L a k - star (cup11 f L k a))
          + s1 χ (cup01 f L x k) := by abel
    _ = _ := by
      rw [local_flip02 f L, local_flip11 f L χ sim, hx, ha, hk]
      have h21 : H21 f L 0 k = 0 := by funext g h; simp [H21]
      rw [h21]
      funext g h
      simp only [H12, s1, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, sub_left, sub_right, mul_sub]
      abel


/-- Naturality under restriction and inflation. -/
theorem H12_res {Δ : Type*} [Group Δ] (π : Δ →* Γ) (a : Γ → W) (z : Γ → Γ → W) :
    H12 f (fun g => a (π g)) (fun g h => z (π g) (π h)) =
      fun g h => H12 f a z (π g) (π h) := by
  funext g h
  simp only [H12, map_mul]

end Selmer.Bar

#print axioms Selmer.Bar.d1_d0
#print axioms Selmer.Bar.d2_d1
#print axioms Selmer.Bar.leibniz01
#print axioms Selmer.Bar.leibniz10
#print axioms Selmer.Bar.leibniz11
#print axioms Selmer.Bar.local_flip02
#print axioms Selmer.Bar.local_flip11
#print axioms Selmer.Bar.global_flip
#print axioms Selmer.Bar.global_cycle
#print axioms Selmer.Bar.local_cycle
#print axioms Selmer.Bar.H12_res

