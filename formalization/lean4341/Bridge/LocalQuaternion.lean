import Bridge.Shear
import Mathlib.FieldTheory.Finite.Basic

/-!
# A uniform second-commutator sign word

For a plane action containing SL₂ over a field of odd characteristic
in which −1 is a sum of two squares, one double commutator acts
as −I. Over every finite prime field this includes p=3.

In the standard basis take I = [[0,1],[-1,0]], J = [[a,b],[b,-a]],
K = IJ, where a²+b² = −1. Then R=(1+I+J+K)/2 cycles I,J,K.
Consequently [R,I]=K, [R,J]=I and [[R,I],[R,J]]=−1.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
namespace ECPoints.Local.Euler
open Selmer Selmer.Scalar ResidualImage

section Plane
variable {G k : Type*} [Group G] [Field k] (ρ : G →* Plane k)

theorem action_comm (x y : G) (f : k × k → k × k)
    (h : ∀ v, ρ x (ρ y v) = f (ρ y (ρ x v))) :
    ∀ v, ρ (comm x y) v = f v := by
  intro v
  obtain ⟨u,rfl⟩ := (ρ (y*x)).surjective v
  have he : comm x y * (y*x) = x*y := by
    rw [Scalar.comm,mul_assoc,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  rw [← LinearEquiv.mul_apply,← map_mul,he,map_mul,map_mul,
    LinearEquiv.mul_apply,LinearEquiv.mul_apply,h]

theorem quaternion_word (h : Full ρ) (two : (2 : k) ≠ 0)
    (a b : k) (hab : a^2 + b^2 = -1) :
    ∃ r i j : G, ∀ v, ρ (comm (comm r i) (comm r j)) v = -v := by
  obtain ⟨i, hi⟩ := h 0 1 (-1) 0 (by ring)
  obtain ⟨j, hj⟩ := h a b b (-a) (by linear_combination -hab)
  obtain ⟨r, hr⟩ := h ((1+a+b)/2) ((1+b-a)/2) ((-1+b-a)/2) ((1-a-b)/2)
    (by field_simp; linear_combination -2 * hab)
  have hK : Acts (ρ (comm r i)) b (-a) (-a) (-b) := by
    let f : k × k → k × k := fun v => (b*v.1 + -a*v.2, -a*v.1 + -b*v.2)
    have he : ∀ v, ρ r (ρ i v) = f (ρ i (ρ r v)) := by
      rintro ⟨x,y⟩
      rw [hi,hr,hr,hi]
      apply Prod.ext <;> dsimp only [f]
      · field_simp
        linear_combination (y-x)*hab
      · field_simp
        linear_combination (-x-y)*hab
    exact fun x y => action_comm ρ r i f he (x,y)
  have hI : Acts (ρ (comm r j)) 0 1 (-1) 0 := by
    let f : k × k → k × k := fun v => (0*v.1 + 1*v.2, -1*v.1 + 0*v.2)
    have he : ∀ v, ρ r (ρ j v) = f (ρ j (ρ r v)) := by
      rintro ⟨x,y⟩
      rw [hj,hr,hr,hj]
      apply Prod.ext <;> dsimp only [f] <;> field_simp <;> ring
    exact fun x y => action_comm ρ r j f he (x,y)
  refine ⟨r,i,j,action_comm ρ _ _ (fun v => -v) ?_⟩
  rintro ⟨x,y⟩
  rw [hI,hK,hK,hI]
  apply Prod.ext <;> dsimp only [Prod.fst_neg,Prod.snd_neg] <;> ring

end Plane

theorem prime_word {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (ρ : G →* Plane (ZMod p)) (h : Full ρ) (two : (2 : ZMod p) ≠ 0) :
    ∃ r i j : G, ∀ v, ρ (comm (comm r i) (comm r j)) v = -v := by
  obtain ⟨a,b,hab⟩ := ZMod.sq_add_sq p (-1)
  exact quaternion_word ρ h two a b hab

#print axioms quaternion_word
#print axioms prime_word
end ECPoints.Local.Euler
