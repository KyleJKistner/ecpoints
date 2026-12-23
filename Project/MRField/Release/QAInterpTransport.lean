import MRField.Release.QAInterpApplication
import MRField.Release.QAInterpChoices

/-! The transported endomorphisms are actual actions. The image bound
and regularity suffice, including when projection has a denominator. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 860000
namespace QAInterp
open MRField MRField.Orbit MRChecks.Power MRChecks.Action Finset
open scoped Classical
namespace Transport

variable {k : Type} [Field k] {A : SAV.AbVar k} {p t d : ℕ} [hp : Fact p.Prime]
    {V P : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup P] [Module (Coeff.O p t) P]
    (T : Transport A p t V P)
    (image : ∀ z : V, Coeff.pi p t ^ d • z ∈ LinearMap.range T.f)

include image in
theorem extend_eq (a b : Module.End (Coeff.O p t) V)
    (eq : ∀ x, a (T.f x) = b (T.f x)) (y : V) : a y = b y := by
  obtain ⟨x,hx⟩ := image y
  apply T.reg d
  dsimp only
  rw [← map_smul,← map_smul,← hx,eq]

include image in
theorem act_one (x : P) : T.act 1 x = x := by
  apply T.inj
  rw [T.stable]
  refine T.extend_eq image (T.ambient 1) (LinearMap.id) ?_ (T.inc x)
  intro z
  rw [← T.project,map_one]
  rfl

include image in
theorem act_mul (g h : SAV.GK k) (x : P) :
    T.act (g*h) x = T.act g (T.act h x) := by
  apply T.inj
  rw [T.stable,T.stable,T.stable]
  refine T.extend_eq image (T.ambient (g*h)) (T.ambient g * T.ambient h) ?_ (T.inc x)
  intro z
  rw [Module.End.mul_apply,← T.project,← T.project,← T.project,map_mul]
  rfl

def representation (image : ∀ z : V, Coeff.pi p t ^ d • z ∈ LinearMap.range T.f) :
    SAV.GK k →* Module.End (Coeff.O p t) P where
  toFun := T.act
  map_one' := LinearMap.ext (T.act_one image)
  map_mul' g h := LinearMap.ext (T.act_mul image g h)

variable [NumberField k] {m l M : ℕ} (G : Grid k p m t l M) (u v : Fin l → Fin M)
    (b : Bool) (H : Finset (Fin l))

def atAction (image : ∀ z : V, Coeff.pi p t ^ d • z ∈ LinearMap.range T.f) :
    SAV.GK k →* Module.End (Coeff.O p t) P where
  toFun := T.twist (weight G u v (actSign p t b) H)
  map_one' := by
    apply LinearMap.ext
    intro x
    simp only [twist,weight,map_one,one_smul,T.act_one image]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    simp only [twist,weight,map_mul,LinearMap.smul_apply,Module.End.mul_apply,
      map_smul,mul_smul,T.act_mul image]
    exact smul_comm _ _ _

theorem weight_upper (j : Fin l) (J : Finset (Fin l)) (out : j ∉ J)
    (g : SAV.GK k) (x : P) :
    T.twist (weight G u v (actSign p t b) (insert j J)) g x =
      factor (Coeff.pi p t) (slope G u v (actSign p t b) g) (insert j J) (j::J.toList) •
        T.twist (weight G u v (actSign p t b) ∅) g x := by
  have nd : (j::J.toList).Nodup := List.nodup_cons.mpr ⟨by simpa using out,J.nodup_toList⟩
  have eq := action G u v (actSign p t b) ∅ (insert j J) (by simp) _ nd (by simp) g
  rw [empty_union] at eq
  simp only [twist,LinearMap.smul_apply,← mul_smul,eq]

theorem residual_action {W : Type} [AddCommGroup W] [Module (Coeff.O p t) W]
    (red : P →ₗ[Coeff.O p t] W) (kill : ∀ x : W, Coeff.pi p t • x = 0)
    (g : SAV.GK k) (x : P) :
    red (T.twist (weight G u v (actSign p t b) H) g x) = red (T.act g x) := by
  change red (weight G u v (actSign p t b) H g • T.act g x) = _
  refine (map_smul red (weight G u v (actSign p t b) H g) (T.act g x)).trans ?_
  simp only [weight,← digit_eq,add_smul,
    one_smul,mul_smul,kill,add_zero]

end Transport
end QAInterp
#print axioms QAInterp.Transport.representation
#print axioms QAInterp.Transport.atAction
#print axioms QAInterp.Transport.weight_upper
#print axioms QAInterp.Transport.residual_action
