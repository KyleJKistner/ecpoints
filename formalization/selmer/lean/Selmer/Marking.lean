import Selmer.CyclotomicInertia
import Selmer.LocalSwitch

/-!
# A marked global character from the root of unity

The power-residue character is built on the global group, and its
restriction to inertia at every other site of different residue
characteristic is proved trivial.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Cyclotomic
open KummerAction Boundary Finset

variable {k F K Γ : Type*} [Field k] [Field F] [Field K] [Group Γ]
  {D : Roots k F} {J : Reduction D K} {e : ℕ}

theorem exhaust {x z : F} {q : ℕ} (nq : (q : F) ≠ 0)
    (hx : x^q = 1) (hp : ∀ a : ℕ, 0 < a → a < q → x^a ≠ 1)
    (hz : z ^ q = 1) : ∃ a : ℕ, z = x^a := by
  by_contra hn
  have h : ∑ i ∈ range q, (∑ j ∈ range q, (x^i*z)^j) = 0 := by
    apply sum_eq_zero
    intro i hi
    apply KummerAction.geom
    · rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul,hx,one_pow,hz,one_mul]
    · intro eq
      have lt := mem_range.mp hi
      apply hn
      refine ⟨q-i,?_⟩
      have nx : x^i ≠ 0 := fun h => zero_ne_one (by simpa only [h,zero_mul] using eq)
      apply mul_left_cancel₀ nx
      rw [eq,← pow_add,Nat.add_sub_of_le lt.le,hx]
  have vanish (j : ℕ) (hj : j ∈ range q) (ne : j ≠ 0) :
      ∑ i ∈ range q, (x^i*z)^j = 0 := by
    have v := KummerAction.geom (x := x^j) (n := q)
      (by rw [← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow])
      (hp j (Nat.pos_of_ne_zero ne) (mem_range.mp hj))
    have sq (i : ℕ) : (x^i*z)^j = (x^j)^i * z^j := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
    simp only [sq, ← sum_mul, v, zero_mul]
  have qpos : 0 < q := Nat.pos_of_ne_zero fun e => nq (by rw [e,Nat.cast_zero])
  rw [sum_comm,sum_eq_single_of_mem 0 (mem_range.mpr qpos) vanish] at h
  exact nq (by simpa using h)

namespace Uniformizer
variable (U : Uniformizer J e) (X : Radical D (e*D.p+1)) (L : Γ →* (F →+* F))

include X in
theorem act_pow (g : Γ) : ∃ a : ℕ, L g (U.x : F) = (U.x : F)^a := by
  have hp : (U.x : F)^(e*D.p+1) = 1 := by
    rw [← Subring.coe_pow,U.power,Subring.coe_one]
  apply exhaust X.hn hp
  · intro a h₁ h₂ eq
    exact U.primitive a h₁ h₂ (Subtype.ext (by rw [Subring.coe_pow,eq,Subring.coe_one]))
  · rw [← map_pow,hp,map_one]

theorem cast_eq {i j : ℕ} (h : (U.x : F)^i = (U.x : F)^j) : (i : K) = (j : K) := by
  have h' : U.x^i = U.x^j := Subtype.ext (by rw [Subring.coe_pow,Subring.coe_pow,h])
  have hn : 1-U.x ≠ 0 := sub_ne_zero.mpr fun eq => U.pi_ne (by rw [π,← eq,Subring.coe_one,sub_self])
  have b : geom U.x i = geom U.x j := mul_left_cancel₀ hn (by rw [geom_sub,geom_sub,h'])
  rw [← red_geom J.red U.red i,← red_geom J.red U.red j,b]


theorem residue_power (g : Γ) {a : ℕ} (act : L g (U.x : F) = (U.x : F)^a) :
    ((a : K)^e)^D.p = 1 := by
  have hp : (U.x^a)^(e*D.p+1) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul,U.power,one_pow]
  have prim (i : ℕ) (hi : 0 < i) (hlt : i < e*D.p+1) : (U.x^a)^i ≠ 1 := by
    intro h
    apply U.primitive i hi hlt
    apply Subtype.ext
    apply (L g).injective
    rw [Subring.coe_pow, map_pow, act, ← Subring.coe_pow, ← Subring.coe_pow,
      h, Subring.coe_one,map_one]
  have p := product hp prim
  rw [← geom_sub,mul_pow,mul_assoc,← product U.power U.primitive] at p
  have hn : 1-U.x ≠ 0 := sub_ne_zero.mpr fun eq => U.pi_ne (by rw [π,← eq,Subring.coe_one,sub_self])
  have eq := congrArg J.red (mul_left_cancel₀ (pow_ne_zero _ hn) p)
  have hred : J.red (factor (U.x^a) (e*D.p)) = J.red (factor U.x (e*D.p)) := by
    have ha : J.red (U.x^a) = 1 := by rw [map_pow,U.red,one_pow]
    simp only [factor,map_prod, red_geom J.red ha,red_geom J.red U.red]
  rw [map_mul, map_pow,red_geom J.red U.red a,hred,pow_mul] at eq
  exact mul_right_cancel₀ (red_factor J.red U.red U.ch) (eq.trans (one_mul _).symm)

def residueRoots (J : Reduction D K) : Roots k K where
  p := D.p
  char := D.char
  rep := D.rep
  prime_to := J.prime_to
  u := J.redζ 1
  power := J.redζ_torsion _
  nontrivial := fun eq => one_ne_zero (J.redζ_injective (eq.trans J.redζ_zero.symm))

include X in
theorem exists_digit (g : Γ) :
    ∃ r : k, ∀ a : ℕ, L g (U.x : F) = (U.x : F)^a → J.redζ r = (a : K)^e := by
  obtain ⟨a,h⟩ := U.act_pow X L g
  obtain ⟨r,hr⟩ := (residueRoots J).exhaust _ (U.residue_power L g h)
  obtain ⟨n,rfl⟩ := D.rep r
  rw [Roots.nat] at hr
  refine ⟨n,fun i hi => ?_⟩
  rw [J.redζ_nat, U.cast_eq (hi.symm.trans h)]
  exact hr


def η : Direction Γ k where
  ψ g := (U.exists_digit X L g).choose
  add g h := by
    obtain ⟨a,ha⟩ := U.act_pow X L g
    obtain ⟨b,hb⟩ := U.act_pow X L h
    have eq : L (g*h) (U.x : F) = (U.x : F)^(a*b) := by
      rw [Roots.comp_apply,hb,map_pow,ha,pow_mul]
    apply J.redζ_injective
    rw [(U.exists_digit X L _).choose_spec _ eq, J.redζ_add,
      (U.exists_digit X L g).choose_spec _ ha, (U.exists_digit X L h).choose_spec _ hb,
      Nat.cast_mul,mul_pow]

theorem at_inertia (g : Γ)
    (inert : ∀ x y : J.B, L g (x : F) = (y : F) → J.red y = J.red x) :
    (U.η X L).ψ g = X.exponent L g := by
  obtain ⟨a,h⟩ := U.act_pow X L g
  apply J.redζ_injective
  rw [U.inertia X L g inert h]
  exact (U.exists_digit X L g).choose_spec _ h

theorem at_power (g : Γ) {a : ℕ} (act : L g (U.x : F) = (U.x : F)^a) :
    J.redζ ((U.η X L).ψ g) = (a : K)^e :=
  (U.exists_digit X L g).choose_spec _ act


theorem off {K' : Type*} [Field K'] (C : Reduction D K')
    (neq : ((e*D.p+1 : ℕ) : K') ≠ 0) (g : Γ)
    (inert : ∀ x y : C.B, L g (x : F) = (y : F) → C.red y = C.red x) :
    (U.η X L).ψ g = 0 := by
  have hp : (U.x : F)^(e*D.p+1) = 1 := by rw [← Subring.coe_pow,U.power,Subring.coe_one]
  let x : C.B := ⟨U.x,C.integral _ _ (Nat.succ_pos _) (by rw [hp]; exact C.B.one_mem)⟩
  have hx : x^(e*D.p+1) = 1 := Subtype.ext (by rw [Subring.coe_pow,Subring.coe_one];exact hp)
  obtain ⟨a,h⟩ := U.act_pow X L g
  have hred : C.red (x^a) = C.red x := inert x (x^a) (by rw [Subring.coe_pow];exact h)
  let z := x^a * x^(e*D.p)
  have hz : z^(e*D.p+1) = 1 := by
    unfold z
    rw [mul_pow,← pow_mul,Nat.mul_comm a,pow_mul,hx,one_pow,
      ← pow_mul,Nat.mul_comm (e*D.p) _,pow_mul,hx,one_pow,one_mul]
  have hzr : C.red z = 1 := by
    unfold z
    rw [map_mul,hred,← map_mul,← pow_succ',hx,map_one]
  have he : z = 1 := by
    by_contra hn
    have w := geom_sub z (e*D.p+1)
    rw [hz,sub_self] at w
    have h0 := (mul_eq_zero.mp w).resolve_left (sub_ne_zero.mpr (Ne.symm hn))
    apply neq
    rw [← red_geom C.red hzr,h0,map_zero]

  have eq : x^a=x := by
    calc
      x^a = x^a * (x^(e*D.p)*x) := by rw [← pow_succ,hx,mul_one]
      _ = x := by rw [← mul_assoc,show x^a*x^(e*D.p)=1 from he,one_mul]
  have act : L g (U.x : F) = (U.x : F)^1 := by
    rw [h,pow_one]
    exact (Subring.coe_pow C.B x a).symm.trans (congrArg Subtype.val eq)
  apply J.redζ_injective
  rw [U.at_power X L g act,J.redζ_zero,Nat.cast_one,one_pow]

end Uniformizer
end Selmer.Cyclotomic

#print axioms Selmer.Cyclotomic.Uniformizer.η
#print axioms Selmer.Cyclotomic.Uniformizer.at_inertia
#print axioms Selmer.Cyclotomic.Uniformizer.off

