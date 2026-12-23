import MRField.Release.Selmer.ArithDual

/-!
# Scalar Bockstein lifting over a finite principal thickening

A continuous two-cocycle of the residual twist lifts to an actual
two-cocycle when residual H³ vanishes. At each successive power of t
the divided differential is a residual three-cocycle. All choices of
sections and of division act on coefficient values alone.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Primitive Boundary Filter ContinuousFibre ScalarRealization.Compact

variable {Γ R k : Type*} [CommRing R] [Field k] {θ : R →+* k} {t : R}

/-- A principal nilpotent residue map, as for reduction from ℤ/pᵃ. -/
structure Step (θ : R →+* k) (t : R) : Prop where
  onto : Function.Surjective θ
  ker : ∀ x, θ x = 0 → ∃ y, x = t * y
  nil : ∃ n : ℕ, t ^ n = 0

namespace Step
variable (D : Step θ t)

include D in
theorem zero : θ t = 0 := by
  obtain ⟨n,h⟩ := D.nil
  exact eq_zero_of_pow_eq_zero (n := n) (by rw [← map_pow,h,map_zero])

include D in
theorem cancel {r a b : R} (nz : r ≠ 0) (eq : r * a = r * b) : θ a = θ b := by
  by_contra ne
  have e : θ (a-b) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr ne
  obtain ⟨u,hu⟩ := D.onto ((θ (a-b))⁻¹)
  obtain ⟨v,hv⟩ := D.ker (1 - (a-b)*u)
    (by rw [map_sub,map_one,map_mul,hu,mul_inv_cancel₀ e,sub_self])
  obtain ⟨n,hn⟩ := D.nil
  have h : r * (t*v) = r := by
    rw [← hv,mul_sub,mul_one,← mul_assoc,mul_sub,eq,sub_self,zero_mul,sub_zero]
  have p (m : ℕ) : r * (t*v)^m = r := by
    induction m with
    | zero => rw [pow_zero,mul_one]
    | succ m ih => rw [pow_succ,← mul_assoc,ih,h]
  apply nz
  rw [← p n,mul_pow,hn,zero_mul,mul_zero]

def lift (x : k) : R := (D.onto x).choose
theorem reduced (x : k) : θ (D.lift x) = x := (D.onto x).choose_spec

def divide (x : R) : R := by
  classical
  exact if h : θ x = 0 then (D.ker x h).choose else 0

theorem divided (x : R) (hx : θ x = 0) : t * D.divide x = x := by
  unfold divide
  rw [dif_pos hx]
  exact (D.ker x hx).choose_spec.symm

end Step

variable {N : Γ → Filter Γ}

theorem lc₂_map {X Y : Type*} (q : X → Y) {a : Γ → Γ → X} (h : LC₂ N a) :
    LC₂ N (fun g i => q (a g i)) := by
  intro g i
  obtain ⟨P,hP,Q,hQ,e⟩ := h g i
  exact ⟨P,hP,Q,hQ,fun x hx y hy => congrArg q (e x hx y hy)⟩

theorem lc₃_map {X Y : Type*} (q : X → Y) {a : Γ → Γ → Γ → X} (h : LC₃ N a) :
    LC₃ N (fun g i j => q (a g i j)) := by
  intro g i j
  obtain ⟨P,hP,Q,hQ,U,hU,e⟩ := h g i j
  exact ⟨P,hP,Q,hQ,U,hU,fun x hx y hy z hz => congrArg q (e x hx y hy z hz)⟩

variable [Group Γ] {ω : Γ →* R} {χ : Γ →* k}

def scalar (ω : Γ →* R) : Γ →* Module.End R R where
  toFun g := LinearMap.mulLeft R (ω g)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]

theorem lc_scalar (lc : LC₁ N ω) : LC₁ N (scalar ω) :=
  fun g => (lc g).mono fun _ h => congrArg (LinearMap.mulLeft R) h

theorem lc_d₂ (mul : MulCont N) (lc : LC₁ N ω)
    {a : Γ → Γ → R} (ha : LC₂ N a) : LC₃ N (d₂ ω a) :=
  d2_lc mul (lc_scalar lc) ha

theorem red_d₂ (char : ∀ g, θ (ω g) = χ g) (a : Γ → Γ → R) (g i j : Γ) :
    d₂ χ (fun x y => θ (a x y)) g i j = θ (d₂ ω a g i j) := by
  simp only [d₂,map_sub,map_add,map_mul,char]

variable (D : Step θ t) (char : ∀ g, θ (ω g) = χ g)
  (mul : MulCont N) (lc : LC₁ N ω) (van : Vanishing χ N)

include D char in
theorem divided_closed (r : R) (nz : r ≠ 0)
    (a : Γ → Γ → R) (c : Γ → Γ → Γ → R) (eq : d₂ ω a = r • c) :
    d₃ χ (fun x y z => θ (c x y z)) = 0 := by
  have h := d₃_d₂ ω a
  rw [eq,map_smul] at h
  funext x y z w
  have hz : r * d₃ ω c x y z w = 0 :=
    congrFun (congrFun (congrFun (congrFun h x) y) z) w
  have e := D.cancel (a := d₃ ω c x y z w) (b := 0) nz (hz.trans (mul_zero r).symm)
  simpa only [d₃,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_sub,map_mul,char,
    map_zero,Pi.zero_apply] using e

include D char mul lc van in
theorem lift_cycle (z : ScalarRealization.cycles χ N) :
    ∃ a : MixedTrace.cycles ω N, ∀ g h, θ (a.val g h) = z.val g h := by
  obtain ⟨hz,dz⟩ := ScalarRealization.mem_cycles.mp z.property
  have step (i : ℕ) : ∃ a : Γ → Γ → R, LC₂ N a ∧
      (∀ g h, θ (a g h) = z.val g h) ∧
      ∃ c, LC₃ N c ∧ d₂ ω a = t^(i+1) • c := by
    induction i with
    | zero =>
      let a := fun g h => D.lift (z.val g h)
      have ha := lc₂_map D.lift hz
      have red : (fun g h => θ (a g h)) = z.val :=
        funext fun _ => funext fun _ => D.reduced _
      refine ⟨a,ha,fun _ _ => D.reduced _,_,lc₃_map D.divide (lc_d₂ mul lc ha),?_⟩
      funext g h j
      rw [pow_one]
      exact (D.divided _ (by rw [← red_d₂ char a,red,dz]; rfl)).symm
    | succ i ih =>
      obtain ⟨a,ha,red,c,hc,dc⟩ := ih
      by_cases zero : t^(i+1) = 0
      · exact ⟨a,ha,red,0,(c3 R R N).zero_mem,by rw [dc,zero,zero_smul,smul_zero]⟩
      obtain ⟨b,hb,db⟩ := van _ (lc₃_map θ hc)
        (divided_closed D char _ zero a c dc)
      let u := fun g h => D.lift (b g h)
      have hu : LC₂ N u := lc₂_map D.lift hb
      have du : (fun g h => θ (u g h)) = b := funext fun _ => funext fun _ => D.reduced _
      let v := c - d₂ ω u
      have hv : LC₃ N v := (c3 R R N).sub_mem hc (lc_d₂ mul lc hu)
      have dv (g h j : Γ) : θ (v g h j) = 0 := by
        rw [show v g h j = c g h j - d₂ ω u g h j from rfl,map_sub,← red_d₂ char u,
          du,db,sub_self]
      refine ⟨a - t^(i+1) • u,(c2 R R N).sub_mem ha ((c2 R R N).smul_mem _ hu),?_,
        _,lc₃_map D.divide hv,?_⟩
      · intro g h
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,red,map_mul,map_pow,
          D.zero,zero_pow (Nat.succ_ne_zero i),zero_mul,sub_zero]
      · change MixedTrace.differential ω (a - t^(i+1) • u) = _
        rw [map_sub,map_smul]
        change d₂ ω a - t^(i+1) • d₂ ω u = _
        rw [dc,← smul_sub,pow_succ t (i+1),mul_smul]
        exact congrArg (t^(i+1) • ·) (funext fun g => funext fun h => funext fun j =>
          (D.divided (v g h j) (dv g h j)).symm)
  obtain ⟨n,hn⟩ := D.nil
  obtain ⟨a,ha,red,c,_,dc⟩ := step n
  rw [pow_succ,hn,zero_mul,zero_smul] at dc
  exact ⟨⟨a,ha,dc⟩,red⟩

end Selmer.ArithInv
#print axioms Selmer.ArithInv.Step.cancel
#print axioms Selmer.ArithInv.divided_closed
#print axioms Selmer.ArithInv.lift_cycle
