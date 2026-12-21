import Selmer.LineGroup
import Selmer.Residual

/-!
# The local test at a ramified width-one place

Work on representatives. The tame relation places the inertia value on
the invariant line. Local self-annihilation, transversality and isotropy
of the unramified and submodule images suffice to force the other
coordinate to vanish. No coordinate formula for the Tate pairing is used.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line

variable {Γ D k : Type*} [Group Γ] [Group D] [Field k]

namespace Plane
variable (P : Plane Γ k)

def act (g : Γ) (v : k × k) : k × k :=
  (P.l g * v.1 + P.b g * v.2, P.m g * v.2)

/-- A fixed vector outside the submodule gives an equivariant splitting. -/
theorem fixed (ns : P.Nonsplit) (v : k × k) :
    (∀ g, P.act g v = v) ↔ v.2 = 0 ∧ ∀ g, P.l g * v.1 = v.1 := by
  constructor
  · intro h
    have fst (g : Γ) : P.l g * v.1 + P.b g * v.2 = v.1 :=
      congrArg Prod.fst (h g)
    have z : v.2 = 0 := by
      by_contra nv
      apply ns
      refine ⟨-v.1 / v.2,fun g => ?_⟩
      have snd : P.m g * v.2 = v.2 := congrArg Prod.snd (h g)
      have hm : P.m g = 1 := mul_right_cancel₀ nv (snd.trans (one_mul _).symm)
      rw [hm, ← mul_div_assoc, eq_div_iff nv]
      linear_combination fst g
    exact ⟨z,fun g => by simpa only [z,mul_zero,add_zero] using fst g⟩
  · rintro ⟨z,h⟩ g
    exact Prod.ext (by simp [act,z,h]) (by simp [act,z])

/-- The relation between Frobenius and tame inertia is required only
on the chosen tables Z of local cocycles, so the local map can be taken
on the original decomposition group. The generator condition describes
the finite quotient recording these tables. -/
structure Site (D : Type*) [Group D] where
  loc : D →* Γ
  F : D
  T : D
  q : ℕ
  odd : (2 : k) ≠ 0
  congr : (q : k) = 1
  unram : ∀ v, P.act (loc T) v = v
  upper : P.l (loc F) = 1
  lower : P.m (loc F) = 1
  shear : P.b (loc F) ≠ 0
  Z : Submodule k (D → k × k)
  W : Submodule k (D → k × k)
  includeW : W ≤ Z
  closed : ∀ y ∈ Z, ∀ g h, y (g*h) = y g + P.act (loc g) (y h)
  tame : ∀ y ∈ Z, y (F*T) = y (T^q*F)
  generated : ∀ y ∈ Z, ∀ g, ∃ i j : ℕ, y g = y (F^i*T^j)
  pair : (D → k × k) →ₗ[k] ((D → k × k) →ₗ[k] k)
  symmetric : ∀ y ∈ Z, ∀ z ∈ Z, pair y z = pair z y
  submodule : ∀ y ∈ Z, (∀ g, (y g).2 = 0) → pair y y = 0
  maximal : ∀ y ∈ Z, y ∈ W ↔ ∀ z ∈ W, pair y z = 0
  unramified : ∃ u ∈ Z, (u F).2 = 1 ∧ u T = 0 ∧ pair u u = 0
  transverse : ∀ y ∈ W, y T = 0 → ∃ v, ∀ g, y g = P.act (loc g) v - v

theorem act_mul (g h : Γ) (v : k × k) :
    P.act (g*h) v = P.act g (P.act h v) := by
  apply Prod.ext <;> simp only [act,map_mul,P.mul] <;> ring

namespace Site
variable {P} (S : P.Site D)

def Projected (x : Γ → k) : Prop :=
  ∃ y ∈ S.W, ∃ w : k, ∀ g, x (S.loc g) = (y g).2 + (P.m (S.loc g) * w - w)

theorem inertia_power (y : D → k × k) (hy : y ∈ S.Z) (n : ℕ) :
    y (S.T^n) = (n : k) • y S.T := by
  induction n with
  | zero =>
    have e := S.closed y hy S.T 1
    rw [mul_one, S.unram] at e
    rw [pow_zero, Nat.cast_zero, zero_smul]
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  | succ n ih =>
    rw [pow_succ', S.closed y hy, S.unram, ih, Nat.cast_succ, add_smul, one_smul, add_comm]

theorem unram_power (n : ℕ) (v : k × k) : P.act (S.loc (S.T^n)) v = v := by
  induction n with
  | zero =>
    have e := P.act_mul (S.loc S.T) 1 v
    rw [mul_one,S.unram,S.unram] at e
    rwa [pow_zero,map_one,eq_comm]
  | succ n ih => rw [pow_succ', map_mul, P.act_mul, S.unram, ih]

theorem inertia_image (y : D → k × k) (hy : y ∈ S.Z) : (y S.T).2 = 0 := by
  have e := S.tame y hy
  rw [S.closed y hy, S.closed y hy, S.unram_power, S.inertia_power y hy, S.congr, one_smul,
    add_comm (y S.T)] at e
  have eq : P.l (S.loc S.F) * (y S.T).1 + P.b (S.loc S.F) * (y S.T).2 = (y S.T).1 :=
    congrArg Prod.fst (add_left_cancel e)
  rw [S.upper, one_mul] at eq
  exact (mul_eq_zero.mp (add_left_cancel (eq.trans (add_zero _).symm))).resolve_left S.shear

/-- Zero in the quotient at F forces the entire table onto L. -/
theorem submodule_image (y : D → k × k) (hy : y ∈ S.Z) (zero : (y S.F).2 = 0)
    (g : D) : (y g).2 = 0 := by
  obtain ⟨i,j,e⟩ := S.generated _ hy g
  have pow (n : ℕ) : (y (S.F^n)).2 = 0 := by
    induction n with
    | zero =>
      have z : y 1 = 0 := by simpa using S.inertia_power y hy 0
      rw [pow_zero,z]
      rfl
    | succ n ih =>
      simp only [pow_succ,S.closed y hy,Plane.act,Prod.snd_add,zero,ih,mul_zero,add_zero]
  rw [e,S.closed y hy,S.inertia_power y hy]
  simp only [Prod.snd_add,Plane.act,pow,Prod.smul_snd,S.inertia_image _ hy,smul_zero,
    mul_zero,add_zero]

theorem frobenius_image (y : D → k × k) (hy : y ∈ S.W) : (y S.F).2 = 0 := by
  obtain ⟨u,hu,hf,ht,hp⟩ := S.unramified
  let read : S.W →ₗ[k] k := {
    toFun := fun z => (z.val S.F).2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let cross := (S.pair u).comp S.W.subtype
  have iso (z : S.W) : read z * cross z = 0 := by
    have hz := S.includeW z.property
    let a := (z.val S.F).2
    have sub := S.Z.sub_mem hz (S.Z.smul_mem a hu)
    have h : ((z.val - a • u) S.F).2 = 0 := by
      simp only [Pi.sub_apply,Prod.snd_sub,Pi.smul_apply,Prod.smul_snd,smul_eq_mul,
        hf,mul_one,a,sub_self]
    have v := S.submodule _ sub (S.submodule_image _ sub h)
    have zz := (S.maximal z.val hz).mp z.property z.val z.property
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      zz,hp,S.symmetric z.val hz u hu,mul_zero,sub_zero] at v
    change a * S.pair u z.val = 0
    apply (mul_eq_zero.mp (show 2 * (a * S.pair u z.val) = 0 by
      linear_combination -v)).resolve_left S.odd
  rcases Jump.axis read cross iso with h|h
  · exact LinearMap.congr_fun h ⟨y,hy⟩
  have mem := (S.maximal u hu).mpr (fun z hz => LinearMap.congr_fun h ⟨z,hz⟩)
  obtain ⟨v,hv⟩ := S.transverse u mem ht
  have e : (u S.F).2 = P.m (S.loc S.F) * v.2 - v.2 := congrArg Prod.snd (hv S.F)
  rw [hf,S.lower,one_mul,sub_self] at e
  exact False.elim (one_ne_zero e)

theorem test {x : Γ → k} (h : S.Projected x) :
    x (S.loc S.F) = 0 ∧ x (S.loc S.T) = 0 := by
  obtain ⟨y,hy,w,e⟩ := h
  have triv : P.m (S.loc S.T) = 1 := by
    simpa only [act,mul_one] using congrArg Prod.snd (S.unram (0,1))
  rw [e, e, S.lower, triv, S.frobenius_image y hy, S.inertia_image y (S.includeW hy)]
  simp

end Site
end Plane
end Selmer.Line

#print axioms Selmer.Line.Plane.fixed
#print axioms Selmer.Line.Plane.Site.inertia_image
#print axioms Selmer.Line.Plane.Site.frobenius_image
#print axioms Selmer.Line.Plane.Site.test
