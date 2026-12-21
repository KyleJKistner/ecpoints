import Selmer.ContinuousFibreDiagram

/-!
# Contracting the local bar complex at a silent place

Insert a central element in all positions, with alternating signs, and
apply the inverse of its action minus the identity. Only neighbourhoods
of the inserted element need contain their centre.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace
open Filter Primitive Bar ContinuousFibre

variable {E V G : Type*} [CommRing E] [AddCommGroup V] [Module E V] [Group G]
    {L : G →* Module.End E V} {t : G}

structure SilentElement (L : G →* Module.End E V) (t : G) : Prop where
  central : ∀ g, t * g = g * t
  invert : Function.Bijective ((L t - LinearMap.id) : Module.End E V)

namespace SilentElement

variable (s : SilentElement L t)

def divide : V ≃ₗ[E] V := (LinearEquiv.ofBijective _ s.invert).symm

theorem divide_diff (x : V) : s.divide (L t x - x) = x :=
  (LinearEquiv.ofBijective _ s.invert).symm_apply_apply x

theorem diff_divide (x : V) : L t (s.divide x) - s.divide x = x :=
  (LinearEquiv.ofBijective _ s.invert).apply_symm_apply x

theorem commute (g : G) (x : V) : L g (s.divide x) = s.divide (L g x) := by
  apply s.invert.injective
  change L t (L g (s.divide x)) - L g (s.divide x) =
    L t (s.divide (L g x)) - s.divide (L g x)
  rw [s.diff_divide, ← Module.End.mul_apply, ← map_mul, s.central g,
    map_mul, Module.End.mul_apply, ← map_sub, s.diff_divide]

def one : (G → V) →ₗ[E] V where
  toFun x := s.divide (x t)
  map_add' _ _ := map_add s.divide _ _
  map_smul' _ _ := map_smul s.divide _ _

def two : (G → G → V) →ₗ[E] (G → V) where
  toFun z g := s.divide (z t g - z g t)
  map_add' _ _ := by funext g; simp [add_sub_add_comm]
  map_smul' _ _ := by funext g; simp [smul_sub]

def three : (G → G → G → V) →ₗ[E] (G → G → V) where
  toFun z g h := s.divide (z t g h - z g t h + z g h t)
  map_add' a b := by
    funext g h
    simp only [Pi.add_apply,map_sub,map_add]
    abel
  map_smul' _ _ := by funext g h; simp [smul_sub,smul_add]

theorem low (w : V) : s.one (d0 L w) = w := s.divide_diff w

theorem mid (x : G → V) : s.two (d1 L x) = x - d0 L (s.one x) := by
  funext g
  have e : d1 L x t g - d1 L x g t =
      (L t (x g) - x g) - (L g (x t) - x t) := by
    simp only [d1,s.central g]; abel
  change s.divide (d1 L x t g - d1 L x g t) = x g - (L g (s.divide (x t)) - s.divide (x t))
  rw [e,map_sub,s.divide_diff,map_sub,s.commute]

theorem high (z : G → G → V) : s.three (d2 L z) = z - d1 L (s.two z) := by
  funext g h
  have e : d2 L z t g h - d2 L z g t h + d2 L z g h t =
      (L t (z g h) - z g h) -
        (L g (z t h - z h t) - (z t (g*h) - z (g*h) t) + (z t g - z g t)) := by
    simp only [d2,s.central g,s.central h,map_sub]; abel
  change s.divide (d2 L z t g h - d2 L z g t h + d2 L z g h t) =
    z g h - (L g (s.divide (z t h - z h t)) - s.divide (z t (g*h) - z (g*h) t) +
      s.divide (z t g - z g t))
  rw [e,map_sub,s.divide_diff,map_add,map_sub,s.commute]

variable {N : G → Filter G} (mem : ∀ U ∈ N t, t ∈ U)

include mem in
theorem continuous_two {z : G → G → V} (hz : LC₂ N z) : LC₁ N (s.two z) := by
  intro g
  obtain ⟨U,hU,V,hV,p⟩ := hz t g
  obtain ⟨P,hP,Q,hQ,q⟩ := hz g t
  exact (Filter.eventually_mem_set.mpr (inter_mem hV hP)).mono fun y hy =>
    congrArg s.divide (congrArg₂ (· - ·) (p t (mem U hU) y hy.1) (q y hy.2 t (mem Q hQ)))

include mem in
theorem continuous_three {z : G → G → G → V} (hz : LC₃ N z) : LC₂ N (s.three z) := by
  intro g h
  obtain ⟨U,hU,P,hP,Q,hQ,p⟩ := hz t g h
  obtain ⟨R,hR,W,hW,S,hS,q⟩ := hz g t h
  obtain ⟨T,hT,Y,hY,Z,hZ,r⟩ := hz g h t
  refine ⟨_,inter_mem (inter_mem hP hR) hT,_,inter_mem (inter_mem hQ hS) hY,?_⟩
  intro a ha b hb
  exact congrArg s.divide (congrArg₂ (· + ·)
    (congrArg₂ (· - ·) (p t (mem U hU) a ha.1.1 b hb.1.1)
      (q a ha.1.2 t (mem W hW) b hb.1.2)) (r a ha.2 b hb.2 t (mem Z hZ)))

end SilentElement

#print axioms SilentElement.low
#print axioms SilentElement.mid
#print axioms SilentElement.high
#print axioms SilentElement.continuous_two
#print axioms SilentElement.continuous_three

end Selmer.ExcisionTrace

