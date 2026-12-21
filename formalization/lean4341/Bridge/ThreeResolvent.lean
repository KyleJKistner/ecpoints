import Bridge.SilentCurve

/-!
# The common cubic is forced by the elliptic discriminant

Fukuda–Yoshikawa, arXiv:1503.06449, §4, Lemma 4.1, identify the three
roots of T³−Δ with the partitions into pairs of the four lines in E[3].
Here tangent identities and divided differences prove the needed
identity for one partition of actual geometric torsion points. A
matrix fixing the cyclotomic base moves the resulting root.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix IntermediateField Selmer
open scoped MatrixGroups Matrix
open ECPoints.SilentThree
namespace ECPoints.Curve.Record.Kummer.Resolvent
set_option synthInstance.maxSize 4096
open scoped Classical


section Tangent

variable {K : Type*} [Field K] (W : WeierstrassCurve K)
def psi (x : K) : K := 3*x^4 + W.b₂*x^3 + 3*W.b₄*x^2 + 3*W.b₆*x + W.b₈

theorem psi_three (P : Pt W) (hp : P ≠ 0) (ht : 3 • P = 0) : psi W P.x = 0 := by
  have htw : P + P = -P := by
    rw [← add_eq_zero_iff_eq_neg]
    simpa only [show (3 : ℕ) = 2 + 1 from rfl,succ_nsmul,zero_nsmul,zero_add] using ht
  have hn : P + P ≠ 0 := htw ▸ neg_ne_zero.mpr hp
  obtain ⟨m, hm⟩ := Pt.exists_chord hp hp hn
  have hx := hm.x_add
  rw [htw,Pt.x_neg] at hx
  have hd := hm.tangent_eq
  have he := Pt.eqn hp
  have hi : psi W P.x =
      (W.a₁^2 + 4*W.a₂ + 12*P.x) *
        (P.x^3 + W.a₂*P.x^2 + W.a₄*P.x + W.a₆ - (P.y^2 + W.a₁*P.x*P.y + W.a₃*P.y)) -
      (P.dx^2 + W.a₁*P.dx*P.dy - (W.a₂ + 3*P.x)*P.dy^2) := by
    unfold psi WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
      WeierstrassCurve.b₈ Pt.dx Pt.dy
    ring
  rw [hi,he,sub_self,mul_zero,← hd]
  linear_combination P.dy^2 * hx

end Tangent


section Quartic

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

def d1 (a t : K) := 3*(t^3+a*t^2+a^2*t+a^3) + W.b₂*(t^2+a*t+a^2) +
    3*W.b₄*(t+a) + 3*W.b₆

def d2 (a b t : K) := 3*(t^2+b*t+b^2+a*t+a*b+a^2) + W.b₂*(t+b+a) + 3*W.b₄

theorem d1_zero {a t : K} (ha : psi W a = 0) (ht : psi W t = 0) (hn : a ≠ t) :
    d1 W a t = 0 := by
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hn)
  unfold d1
  unfold psi at *
  linear_combination ha - ht

theorem d2_zero {a b t : K} (hb : d1 W a b = 0) (ht : d1 W a t = 0) (hn : b ≠ t) :
    d2 W a b t = 0 := by
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hn)
  unfold d2
  unfold d1 at *
  linear_combination hb - ht

theorem coeffs [CharZero K] {a b c d : K}
    (ha : psi W a = 0) (hb : psi W b = 0) (hc : psi W c = 0) (hd : psi W d = 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    W.b₂ = -3*(a+b+c+d) ∧ W.b₄ = a*b+a*c+a*d+b*c+b*d+c*d ∧
    W.b₆ = -(a*b*c+a*b*d+a*c*d+b*c*d) ∧ W.b₈ = 3*a*b*c*d := by
  have hb' := d1_zero W ha hb hab
  have hc' := d2_zero W hb' (d1_zero W ha hc hac) hbc
  have hd' := d2_zero W hb' (d1_zero W ha hd had) hbd
  unfold d2 at hc' hd'
  have h2 : W.b₂ = -3*(a+b+c+d) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hcd)
    linear_combination hc' - hd'
  have h4 : W.b₄ = a*b+a*c+a*d+b*c+b*d+c*d := by
    rw [h2] at hc'
    linear_combination hc'/3
  have h6 : W.b₆ = -(a*b*c+a*b*d+a*c*d+b*c*d) := by
    unfold d1 at hb'
    rw [h2,h4] at hb'
    linear_combination hb'/3
  refine ⟨h2,h4,h6,?_⟩
  unfold psi at ha
  rw [h2,h4,h6] at ha
  linear_combination ha

theorem identity [CharZero K] {a b c d : K}
    (ha : psi W a = 0) (hb : psi W b = 0) (hc : psi W c = 0) (hd : psi W d = 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (W.b₄ - 3*(a*b+c*d))^3 = W.Δ := by
  obtain ⟨h2,h4,h6,h8⟩ := coeffs W ha hb hc hd hab hac had hbc hbd hcd
  have he := W.b_relation
  rw [WeierstrassCurve.Δ]
  rw [h2,h4,h6,h8] at he ⊢
  linear_combination (9*(a*b+a*c+a*d+b*c+b*d+c*d) - 9*(a*b+c*d))*he

end Quartic


section Points

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
abbrev LineVector := Fin 2 → F

abbrev point (v : LineVector) : Tate.Geom E := ((Tate.data E three).first v).val

def X (v : LineVector) : QB := (point E v).x

theorem point_nonzero {v : LineVector} (hv : v ≠ 0) : point E v ≠ 0 := by
  intro h
  apply hv
  apply (Tate.data E three).first.injective
  rw [map_zero]
  exact Subtype.ext h

theorem x_root {v : LineVector} (hv : v ≠ 0) : psi (spread E QB) (X E v) = 0 :=
  psi_three _ _ (point_nonzero E hv)
    ((AddMonoid.End.natCast_apply three.val _).symm.trans
      (AddMonoidHom.mem_ker.mp ((Tate.data E three).first v).property))

theorem x_neg (v : LineVector) : X E (-v) = X E v := by
  unfold X point
  rw [map_neg]
  exact Pt.x_neg _

theorem x_ne {v w : LineVector} (h : v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w ∧ v ≠ -w) :
    X E v ≠ X E w := by
  intro he
  rcases (Pt.x_eq_iff (point_nonzero E h.1) (point_nonzero E h.2.1)).mp he with he|he
  · exact h.2.2.1 ((Tate.data E three).first.injective (Subtype.ext he))
  · apply h.2.2.2
    apply (Tate.data E three).first.injective
    rw [map_neg]
    exact Subtype.ext he

theorem x_action (g : GQ) (v : LineVector) :
    g (X E v) = X E ((Tate.rep E three).bar.rho g *ᵥ v) :=
  (Pt.x_act (g : QB →+* QB) (point E v)).symm.trans
    (congrArg Pt.x (Tate.residual_action E three g v))

def a : LineVector := ![1,0]
def b : LineVector := ![0,1]
def c : LineVector := ![1,1]
def d : LineVector := ![1,-1]

def w : QB := (E.b₄ : QB) - 3*(X E a * X E b + X E c * X E d)

theorem w_pow : w E ^ 3 = (E.Δ : QB) := by
  have he := identity (spread E QB) (x_root E (v := a) (by decide +kernel))
    (x_root E (v := b) (by decide +kernel)) (x_root E (v := c) (by decide +kernel))
    (x_root E (v := d) (by decide +kernel)) (x_ne E (by decide +kernel))
    (x_ne E (by decide +kernel)) (x_ne E (by decide +kernel)) (x_ne E (by decide +kernel))
    (x_ne E (by decide +kernel)) (x_ne E (by decide +kernel))
  unfold spread at he
  rw [WeierstrassCurve.map_b₄,WeierstrassCurve.map_Δ] at he
  exact he


theorem w_mem : w E ∈ torsionField E three := by
  apply (mem_fixedField_iff _ _).mpr
  intro g hg
  have h : residual E three g = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hg)
  have hx (v : LineVector) : g (X E v) = X E v := by
    rw [x_action]
    change X E (residual E three g v) = X E v
    rw [h]
    rfl
  simp only [w,map_sub,map_add,map_mul,map_ofNat,map_ratCast,hx]

def T : M := ⟨!![1,1;0,1], by rw [det_fin_two]; norm_num⟩

theorem T_action : (T.val *ᵥ a = a) ∧ (T.val *ᵥ b = c) ∧ (T.val *ᵥ c = -d) ∧
    (T.val *ᵥ d = -b) := by decide +kernel

theorem w_moved (g : GQ) (h : (Tate.rep E three).bar.rho g = T.val) :
    g (w E) ≠ w E := by
  obtain ⟨ha,hb,hc,hd⟩ := T_action
  intro he
  have had : X E a ≠ X E d := x_ne E (by decide +kernel)
  have hbc : X E b ≠ X E c := x_ne E (by decide +kernel)
  have hn : (3 : QB) * (X E a - X E d) * (X E b - X E c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr had)) (sub_ne_zero.mpr hbc)
  apply hn
  simp only [w,map_sub,map_add,map_mul,map_ofNat,map_ratCast,x_action,h,ha,hb,hc,hd,x_neg] at he
  linear_combination he

theorem w_not_mem (n : ℕ) (hf : Function.Surjective (residual E three).asGroupHom) :
    w E ∉ cut (level three n) := by
  obtain ⟨g,hg⟩ := special_onto E three n le_rfl hf T
  intro hw
  exact w_moved E g.val (congrArg Subtype.val hg)
    ((IntermediateField.mem_fixingSubgroup_iff _ _).mp g.property _ hw)

theorem discriminant_noncube (hf : Function.Surjective (residual E three).asGroupHom) :
    ¬ ∃ q : ℚ, E.Δ = q^3 := by
  rintro ⟨q,hq⟩
  have hh := w_pow E
  rw [hq,Rat.cast_pow] at hh
  have hn : (q : QB) ≠ 0 := by
    intro hz
    apply w_not_mem E 0 hf
    rw [hz,zero_pow (by decide)] at hh
    rw [eq_zero_of_pow_eq_zero hh]
    exact zero_mem _
  have hroot : (w E / q)^3 = 1 := by
    rw [div_pow,hh,div_self (pow_ne_zero _ hn)]
  have hμ := level_roots three 0 1 le_rfl _ hroot
  apply w_not_mem E 0 hf
  have hq' : (q : QB) ∈ cut (level three 0) := (mem_fixedField_iff _ _).mpr (fun g _ => map_ratCast g q)
  exact (div_mul_cancel₀ (w E) hn) ▸ mul_mem hμ hq'

end Points

#print axioms psi_three
#print axioms identity
#print axioms w_pow
#print axioms w_mem
#print axioms w_not_mem
#print axioms discriminant_noncube

end ECPoints.Curve.Record.Kummer.Resolvent
