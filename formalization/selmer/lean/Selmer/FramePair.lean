import Selmer.TowerFamily
import Mathlib.Algebra.BigOperators.Fin

/-!
# A two-dimensional Tate frame, its finite quotients and pairing
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame
open Matrix Normalize Boundary ContinuousFibre KummerControl
abbrev Two := Fin 2

variable {R J Γ G : Type*} [CommRing R] [CommRing J]
  [Group Γ] [CommGroup G] [Fintype G] [DecidableEq G]
  (a : Γ →* Matrix Two Two J) (ν : Γ →* G)
  (f : J →+* R)

def reduce : Γ →* Matrix Two Two R := f.mapMatrix.toMonoidHom.comp a

def integral := twist a (1 : Γ →* J)
def action := twist (reduce a f) (1 : Γ →* R)

def level {π : J} {m : ℕ} (onto : Function.Surjective f)
    (ker : ∀ r, f r = 0 ↔ π ^ m ∣ r) :
    Level π m (integral a) (action a f) where
  ρ := f
  surj := onto
  p := (mapVector f).toAddMonoidHom
  onto := (QuotientKernel.vector onto).surj
  kernel x := by
    constructor
    · intro h
      choose y hy using fun i => (ker (x i)).mp (congrFun h i)
      exact ⟨y,funext hy⟩
    · rintro ⟨y,rfl⟩
      exact funext fun i => (ker _).mpr ⟨y i,rfl⟩
  smul := (mapVector f).map_smulₛₗ
  act g x := by
    change f ∘ ((1 : J) • (a g *ᵥ x)) =
      (1 : R) • ((a g).map f *ᵥ (f ∘ x))
    rw [one_smul,one_smul]
    exact funext (f.map_mulVec _ x)

def baseLevel {π : J} {m : ℕ} (onto : Function.Surjective f)
    (ker : ∀ r, f r = 0 ↔ π ^ m ∣ r) :
    Level π m (integral a) (specialized (reduce a f) ν 1) :=
  level a f onto ker

variable [StarRing R] [StarRing J]

def form (R : Type*) [CommRing R] [StarRing R] : Translation.Form R (Two → R) where
  pair x y := x 0 * star (y 1) - x 1 * star (y 0)
  add x y z := by simp only [Pi.add_apply]; ring
  smul r x y := by simp only [Pi.smul_apply,smul_eq_mul]; ring
  skew x y := by simp only [star_sub,StarMul.star_mul,star_star]; ring

theorem nonzero [Nontrivial R] :
    (form R).pair (Pi.single 0 1) (Pi.single 1 1) ≠ 0 := by
  simp [form,Pi.single_apply]

/-- A representation which is the product of a scalar unitary character
and a matrix representation with star-fixed entries. -/
def HasDet (a : Γ →* Matrix Two Two J) (d : Γ →* J) : Prop :=
  ∀ g, ∃ (z : J) (B : Matrix Two Two J),
    z * star z = 1 ∧ (∀ i j, star (B i j) = B i j) ∧ a g = z • B ∧
    d g = B 0 0 * B 1 1 - B 0 1 * B 1 0

variable {a} {d : Γ →* J} (ha : HasDet a d)

include ha in
theorem map_det (starf : ∀ x, f (star x) = star (f x)) :
    HasDet (reduce a f) (f.toMonoidHom.comp d) := by
  intro g
  obtain ⟨z,B,hz,hB,ea,ed⟩ := ha g
  refine ⟨f z,B.map f,by rw [← starf,← map_mul,hz,map_one],?_,?_,?_⟩
  · intro i j
    change star (f (B i j)) = f (B i j)
    rw [← starf,hB]
  · change (a g).map f = _
    rw [ea]
    exact Matrix.ext fun i j => map_mul f z (B i j)
  · change f (d g) = _
    rw [ed,map_sub,map_mul,map_mul]
    rfl

include ha in
theorem similitude (g : Γ) (x y : Two → J) :
    (form J).pair (a g *ᵥ x) (a g *ᵥ y) = d g * (form J).pair x y := by
  obtain ⟨z,B,hz,hB,ea,ed⟩ := ha g
  rw [ea,Matrix.smul_mulVec_assoc,Matrix.smul_mulVec_assoc,Translation.Form.smul,
    Translation.Form.smul_right,← mul_assoc,hz,one_mul,ed]
  simp only [form,Matrix.mulVec,dotProduct,Fin.sum_univ_two,star_add,StarMul.star_mul,hB]
  ring

variable {b : Γ →* Matrix Two Two R} {δ : Γ →* R} (hb : HasDet b δ)
include hb in
theorem universal_sim (g : Γ) (x y : Two → GroupRing R G) :
    (form (GroupRing R G)).pair (universal b ν g x) (universal b ν g y) =
    scalar G (δ g) * (form (GroupRing R G)).pair x y := by
  change (form (GroupRing R G)).pair (gen R (ν g) • ((b g).map (scalar G) *ᵥ x))
    (gen R (ν g) • ((b g).map (scalar G) *ᵥ y)) = _
  have un : gen R (ν g) * star (gen R (ν g)) = 1 := by
    rw [star_gen,← map_mul,mul_inv_cancel,map_one]
  rw [Translation.Form.smul,Translation.Form.smul_right,← mul_assoc,un,one_mul]
  exact similitude (map_det (scalar G) hb (fun _ => (star_scalar _).symm)) g x y

end Selmer.SwitchRing.Frame

#print axioms Selmer.SwitchRing.Frame.baseLevel
#print axioms Selmer.SwitchRing.Frame.universal_sim
