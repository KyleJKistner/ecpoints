import MRField.MixedAction
import MRField.QuotientLevel

/-! # Linear variation of mixed actions on the second coefficient layer -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace MRField.Isogeny
open Orbit
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {p a l : ℕ} [hp : Fact p.Prime] (N : Family ρ p a l)
local notation "ζ" => generator (p^(a+1))

theorem generator_step (x : N.Space) :
    N.action.act (1,ζ⁻¹) x = N.parameter x + x := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective N.C x
  have h : (mixed ρ p a).act (1,ζ⁻¹) y = root p a M y := by
    apply Subtype.ext
    funext i
    change ρ.act 1 (y.val ((ζ⁻¹)⁻¹ * i)) = y.val (ζ * i)
    rw [map_one,inv_inv]
    rfl
  rw [N.act,h,N.forward,← map_add]
  exact congrArg N.q (sub_add_cancel (root p a M y) y).symm

theorem second (x : N.Space) :
    x ∈ level N.parameter 2 ↔ N.parameter (N.parameter x) = 0 := by
  rw [level.mem,pow_two,end_mul]

theorem step_iterate (x : N.Space) (hx : x ∈ level N.parameter 2) (n : ℕ) :
    N.action.act (1,(ζ⁻¹)^n) x = n • N.parameter x + x := by
  induction n with
  | zero =>
    rw [zero_smul,zero_add,pow_zero,show ((1:G),(1:Indices p a)) = 1 from rfl,map_one]
    rfl
  | succ n ih =>
    have he : ((1:G),(ζ⁻¹)^(n+1)) =
        ((1:G),ζ⁻¹) * ((1:G),(ζ⁻¹)^n) := Prod.ext (one_mul _).symm (pow_succ' _ _)
    rw [he,map_mul,end_mul,ih,map_add,map_nsmul,generator_step,generator_step,
      (second N x).mp hx,zero_add,succ_nsmul,add_assoc]

theorem split_variation (g : G) (x : N.Space) (hx : x ∈ level N.parameter 2)
    (hf : N.action.act (g,1) x = x) (t : Indices p a) :
    ∃ n : ℕ, N.action.boundary x (g,t) = n • N.parameter x := by
  obtain ⟨n,hn⟩ := coordinates _ t⁻¹
  have ht : (ζ⁻¹)^n = t := by rw [inv_pow,hn,inv_inv]
  have he : (g,t) = ((1:G),(ζ⁻¹)^n) * (g,1) := Prod.ext (one_mul _).symm (by change t = (ζ⁻¹)^n * 1; rw [ht,mul_one])
  refine ⟨n,?_⟩
  rw [DiscreteAction.boundary,he,map_mul,end_mul,hf,step_iterate N x hx,add_sub_cancel_right]

theorem split_generator (g : G) (x : N.Space) (hf : N.action.act (g,1) x = x) :
    N.action.boundary x (g,ζ⁻¹) = N.parameter x := by
  have he : (g,ζ⁻¹) = ((1:G),ζ⁻¹) * (g,1) := Prod.ext (one_mul _).symm (mul_one _).symm
  rw [DiscreteAction.boundary,he,map_mul,end_mul,hf,generator_step,add_sub_cancel_right]

end MRField.Isogeny
#print axioms MRField.Isogeny.split_variation
#print axioms MRField.Isogeny.split_generator
