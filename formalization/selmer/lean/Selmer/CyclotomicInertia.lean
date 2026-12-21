import Selmer.KummerActionLocal
import Selmer.CyclotomicProduct

/-!
# The Kummer character of q on inertia at q

Compare a power-residue digit of the action on a q-th root of unity
with the action on a p-th root of q, without a reciprocity map.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Cyclotomic
open KummerAction

variable {k F K Γ : Type*} [Field k] [Field F] [Field K] [Group Γ]
  {D : Roots k F} {J : Reduction D K} {e : ℕ}

structure Uniformizer (J : Reduction D K) (e : ℕ) where
  pos : 0 < e
  x : J.B
  power : x^(e*D.p+1) = 1
  primitive : ∀ a : ℕ, 0 < a → a < e*D.p+1 → x^a ≠ 1
  red : J.red x = 1
  ch : ∀ a : ℕ, 0 < a → a < e*D.p+1 → (a : K) ≠ 0

namespace Uniformizer
variable (U : Uniformizer J e) (X : Radical D (e*D.p+1)) (L : Γ →* (F →+* F))

def π : F := 1-(U.x : F)

theorem pi_ne : U.π ≠ 0 := by
  have h := U.primitive 1 Nat.zero_lt_one
    (Nat.succ_lt_succ (Nat.mul_pos U.pos D.pos))
  rw [pow_one] at h
  exact sub_ne_zero.mpr fun h' => h (Subtype.ext h'.symm)


theorem unit_part :
    ∃ b : J.B, X.α = U.π^e * (b : F) ∧ J.red b ≠ 0 ∧
       (b : F)^D.p = ((factor U.x (e*D.p) : J.B) : F) := by
  have eq : U.π^(e*D.p) * ((factor U.x (e*D.p) : J.B) : F) = ((e*D.p+1 : ℕ) : F) := by
    simpa only [map_mul, map_pow, map_sub, map_one, map_natCast, Subring.subtype_apply, π]
      using congrArg J.B.subtype (product U.power U.primitive)
  let b := X.α / U.π^e
  have hb : b^D.p = ((factor U.x (e*D.p) : J.B) : F) := by
    unfold b
    rw [div_pow, ← pow_mul, X.power, ← eq,mul_div_cancel_left₀ _ (pow_ne_zero _ U.pi_ne)]
  let z : J.B := ⟨b,J.integral b D.p D.pos (by rw [hb]; exact Subtype.prop _)⟩
  refine ⟨z,(mul_div_cancel₀ _ (pow_ne_zero _ U.pi_ne)).symm,?_,hb⟩
  have hz : z^D.p = factor U.x (e*D.p) := by
    apply Subtype.ext
    rw [Subring.coe_pow]
    exact hb
  apply (pow_ne_zero_iff D.pos.ne').mp
  rw [← map_pow,hz]
  exact red_factor J.red U.red U.ch


theorem inertia (g : Γ)
    (inert : ∀ x y : J.B, L g (x : F) = (y : F) → J.red y = J.red x)
    {a : ℕ} (act : L g (U.x : F) = (U.x : F)^a) :
    J.redζ (X.exponent L g) = (a : K)^e := by
  obtain ⟨b,hb,nb,hz⟩ := U.unit_part X
  have eq : L g U.π = U.π * ((geom U.x a : J.B) : F) := by
    unfold π
    rw [map_sub,map_one,act]
    simpa only [map_mul,map_sub,map_one,map_pow,Subring.subtype_apply]
      using congrArg J.B.subtype (geom_sub U.x a).symm
  have h := X.action_mul L g
  rw [hb,map_mul,map_pow,eq,mul_pow,mul_assoc,mul_left_comm] at h
  have h' := mul_left_cancel₀ (pow_ne_zero _ U.pi_ne) h
  have hl : L g (b : F) ∈ J.B := by
    apply J.integral _ D.p D.pos
    rw [← map_pow,hz]
    change L g (J.B.subtype (factor U.x (e*D.p))) ∈ _
    simp only [factor,geom,map_prod,map_sum,map_pow,Subring.subtype_apply]
    exact J.B.prod_mem fun _ _ => J.B.sum_mem fun _ _ => by
      rw [act]
      exact J.B.pow_mem (J.B.pow_mem U.x.property _) _
  let c : J.B := ⟨L g (b : F),hl⟩
  have hc : J.zeta (X.exponent L g) * b = geom U.x a ^ e * c := by
    apply Subtype.ext
    rw [Subring.coe_mul,Subring.coe_mul,Subring.coe_pow]
    exact h'
  have res := congrArg J.red hc
  rw [map_mul,map_mul,map_pow,red_geom J.red U.red, inert b c rfl] at res
  exact mul_right_cancel₀ nb res

end Uniformizer
end Selmer.Cyclotomic

