import Selmer.ArithInvOne

/-!
# Lifting scalar local H¹ by division in the algebraic closure

We use compatible coordinates on roots of unity. After Hilbert 90,
one division of the primitive produces a lift with the prescribed
reduction on cochains.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Primitive Boundary Filter ContinuousFibre FibreSubgroup Bar

variable {Γ R k F : Type*} [Group Γ] [CommRing R] [Field k] [Field F]
  {θ : R →+* k} {ω : Γ →* R} {χ : Γ →* k} {N : Γ → Filter Γ}
  {A : Γ →* (F ≃+* F)} {p b : ℕ}

structure Roots (θ : R →+* k) (ω : Γ →* R) (χ : Γ →* k)
    (N : Γ → Filter Γ) (A : Γ →* (F ≃+* F)) (p b : ℕ) where
  orbit : ∀ y, LC₁ N (fun g => A g y)
  small : k → F
  high : R → F
  nonzero : ∀ x, small x ≠ 0
  inj : Function.Injective small
  inj' : Function.Injective high
  add : ∀ x y, small (x+y) = small x * small y
  add' : ∀ x y, high (x+y) = high x * high y
  equiv : ∀ g x, small (χ g * x) = A g (small x)
  equiv' : ∀ g x, high (ω g * x) = A g (high x)
  killed : ∀ x, small x ^ p = 1
  all : ∀ y : F, y ^ (b*p) = 1 → ∃ x, high x = y
  compat : ∀ x, high x ^ b = small (θ x)
  divide : ∀ y : F, y ≠ 0 → ∃ z : F, z ≠ 0 ∧ z ^ b = y

namespace Roots
variable (D : Roots θ ω χ N A p b)

theorem law (x : cycles (scalar χ) N) (g h : Γ) :
    D.small (x.val (g*h)) = D.small (x.val g) * A g (D.small (x.val h)) := by
  have eq : χ g * x.val h - x.val (g*h) + x.val g = 0 :=
    congrFun (congrFun x.property.2 g) h
  have e : x.val (g*h) = x.val g + χ g * x.val h := by
    rw [← add_sub_right_comm] at eq
    exact ((sub_eq_zero.mp eq).symm.trans (add_comm _ _))
  rw [e,D.add,D.equiv]

def ratio (A : Γ →* (F ≃+* F)) (y : F) (g : Γ) := A g y / y

theorem lift_cycle (x : cycles (scalar χ) N) (y : F) (nz : y ≠ 0)
    (principal : ∀ g, A g y = D.small (x.val g) * y) :
    ∃ z : cycles (scalar ω) N, ∀ g, θ (z.val g) = x.val g := by
  obtain ⟨w,nw,hw⟩ := D.divide y nz
  let u := ratio A w
  have low (g : Γ) : u g ^ b = D.small (x.val g) := by
    unfold u ratio
    rw [div_pow,← map_pow,hw,principal,mul_div_cancel_right₀ _ nz]
  choose z hz using fun g => D.all (u g) (by rw [pow_mul,low,D.killed])
  have lc : LC₁ N z := by
    intro g
    apply (D.orbit w g).mono
    intro h he
    apply D.inj'
    rw [hz,hz]
    exact congrArg (fun v => v / w) he
  have law' (g h : Γ) : z (g*h) = z g + ω g * z h := by
    apply D.inj'
    rw [D.add',D.equiv',hz,hz,hz]
    unfold u ratio
    rw [map_mul,map_div₀,mul_comm,div_mul_div_cancel₀ ((map_ne_zero (A g)).mpr nw)]
    rfl
  refine ⟨⟨z,lc,?_⟩,?_⟩
  · funext g h
    change ω g * z h - z (g*h) + z g = 0
    rw [law']
    abel
  · intro g
    apply D.inj
    change D.small (θ (z g)) = _
    rw [← D.compat,hz,low]

end Roots
end Selmer.ArithInv

#print axioms Selmer.ArithInv.Roots.law
#print axioms Selmer.ArithInv.Roots.lift_cycle
