import ECPoints.QuarticExample
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rank inequality for the explicit quartic

We transport the usual base-change homomorphism on points and extend it to
an injection from E(ℚ) × ℤ². The rank here is cardinal module rank over ℤ.
No finite generation assumption is required in the proof.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ECPoints.Descent
open WeierstrassCurve WeierstrassCurve.Affine

section
variable {B G : Type} [AddCommGroup B] [AddCommGroup G]

def adjoinTwo (f : B →+ G) (p q : G) : B × (ℤ × ℤ) →+ G :=
  AddMonoidHom.mk' (fun v => f v.1 + (v.2.1 • p + v.2.2 • q)) (by
    rintro ⟨a,i,j⟩ ⟨b,k,l⟩
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_zsmul]
    abel)

theorem adjoinTwo_injective {f : B →+ G} (hf : Function.Injective f) {p q : G}
    (h : ∀ i j : ℤ, i • p + j • q ∈ f.range → i = 0 ∧ j = 0) :
    Function.Injective (adjoinTwo f p q) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,i,j⟩ he
  change f a + (i • p + j • q) = 0 at he
  obtain ⟨rfl,rfl⟩ := h i j ⟨-a, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_right he).symm⟩
  have ha : a = 0 := hf (by simpa using he)
  rw [ha]
  rfl

theorem two_more {f : B →+ G} {p q : G} (h : Function.Injective (adjoinTwo f p q)) :
    Module.rank ℤ B + 2 ≤ Module.rank ℤ G := by
  have h₀ := (adjoinTwo f p q).toIntLinearMap.rank_le_of_injective h
  have h₁ := rank_add_rank_le_rank_prod ℤ B (M₁ := ℤ × ℤ)
  rw [rank_prod',Module.rank_self,one_add_one_eq_two] at h₁
  exact h₁.trans h₀

end

def E0 : Affine ℚ := ⟨0,0,0,-1,0⟩

variable {K : Type} [Field K] [CharZero K]

theorem base_eq : (E0.baseChange K).toAffine = E K := by
  apply WeierstrassCurve.ext <;> simp [E0, E, WeierstrassCurve.baseChange, WeierstrassCurve.map]

def transport {U V : Affine K} (h : U = V) : U.Point ≃+ V.Point :=
  h ▸ AddEquiv.refl _

def baseInclusion : E0⟮ℚ⟯ →+ Pt K :=
  (transport base_eq).toAddMonoidHom.comp (Point.baseChange (W' := E0) ℚ K)

theorem inclusion_injective : Function.Injective (baseInclusion (K := K)) :=
  (transport base_eq).injective.comp (Point.map_injective (W' := E0) (Algebra.ofId ℚ K))

omit [CharZero K] in private theorem transport_some {U V : Affine K} (h : U = V)
    {x y : K} (hx : U.Nonsingular x y) :
    ∃ hv : V.Nonsingular x y, transport h (.some hx) = .some hv := by
  subst V
  exact ⟨hx,rfl⟩

theorem from_base {p : Pt K} (hp : p ∈ baseInclusion.range) : rationalX p := by
  obtain ⟨r,rfl⟩ := hp
  cases r with
  | zero => change rationalX (baseInclusion 0); rw [map_zero]; exact True.intro
  | @some x y h =>
    unfold baseInclusion
    rw [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,Point.baseChange, Point.map_some]
    obtain ⟨_,e⟩ := transport_some base_eq
      ((E0.baseChange_nonsingular _ _ (Algebra.ofId ℚ K).injective).mpr h)
    rw [e]
    exact ⟨x, by change (x : K) = algebraMap ℚ K x; simp⟩

theorem rank_gain_of_tests [RationalSquares K] {p q : Pt K}
    (hp : ¬ localTest (-1) p) (hq : ¬ localTest 0 q) (hpq : ¬ localTest 0 (p+q)) :
    Module.rank ℤ E0⟮ℚ⟯ + 2 ≤ Module.rank ℤ E0⟮K⟯ := by
  have inj : Function.Injective (adjoinTwo baseInclusion p q) :=
    adjoinTwo_injective inclusion_injective (fun i j h =>
      independent_of_tests p q hp hq hpq i j (from_base h))
  change _ ≤ Module.rank ℤ (E0.baseChange K).toAffine.Point
  rw [base_eq]
  exact two_more inj

end ECPoints.Descent

namespace ECPoints.Example
open ECPoints.Descent WeierstrassCurve WeierstrassCurve.Affine

theorem two_new : Function.Injective (adjoinTwo baseInclusion P Q) :=
  adjoinTwo_injective inclusion_injective (fun i j h => independent i j (from_base h))

/-- Both ranks are the actual ℤ-module ranks of the elliptic-curve point groups. -/
theorem rank_gain :
    Module.rank ℤ E0⟮ℚ⟯ + 2 ≤ Module.rank ℤ E0⟮K⟯ :=
  rank_gain_of_tests tests.1 tests.2.1 tests.2.2

end ECPoints.Example
#print axioms ECPoints.Example.two_new
#print axioms ECPoints.Example.rank_gain
