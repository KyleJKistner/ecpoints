import Bridge.PrimeMarkedSign
import Bridge.ThetaNinety
import Selmer.MarkedCarry
import OAI.NumberTheory.RankCircuits.XL.North.Chill

/-!
# A multiplicative realization of the marked scalar on the absolute local group

A cochain represents a scalar cochain when their difference in geometric
units is a locally constant multiplicative coboundary. The value of any
representative is independent of the choice by Hilbert 90, in the form
already used for the local theta pairing. All inputs of interest have
such representatives. The extension by zero elsewhere also respects
coboundaries and makes no claim about higher Brauer torsion.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked.Brauer
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp



open Arith.LocalCoh
open Selmer.Reciprocity Selmer.Bar
variable {p q : Nat.Primes}
local notation "G" => GQp q
local notation "U" => (Qpbar q)ˣ
local notation "k" => ZMod p

def action (q : Nat.Primes) : GQp q →* Monoid.End (Qpbar q)ˣ where
  toFun g := Units.map g.toRingEquiv.toRingHom.toMonoidHom
  map_one' := MonoidHom.ext fun _ => Units.ext rfl
  map_mul' _ _ := MonoidHom.ext fun _ => Units.ext rfl

lemma action_val (g : G) (x : U) : (action q g x).val = g x.val := rfl

lemma action_lc (x : U) : IsLocallyConstant (fun g => action q g x) :=
  (Curve.localBase q).lc_act x

variable (p) (i : qbar →+* Qpbar q)

/-- Scale between the absolute local base root and the inverse global root. -/
def scale : k := -(LocalCyclic.root_factor p.val i).choose

lemma scale_ne : scale p i ≠ 0 :=
  neg_ne_zero.mpr (LocalCyclic.root_factor p.val i).choose_spec.1

def μ (a : k) : U := Base.root q p (scale p i * a)

lemma mu_val (a : k) : (μ p i a).val = i (tateChar p (-a)) := by
  rw [μ,scale,neg_mul,← mul_neg]
  exact (LocalCyclic.root_factor p.val i).choose_spec.2 (-a)

lemma mu_div (a b : k) : μ p i a / μ p i b = μ p i (a-b) := by
  rw [μ,μ,μ,mul_sub,AddChar.map_sub_eq_div]

lemma mu_injective : Injective (μ p i) := fun _ _ h =>
  mul_left_cancel₀ (scale_ne p i) (Base.inj_root q p h)

lemma mu_exists (x : U) (h : x ^ p.val = 1) : ∃ a, μ p i a = x := by
  obtain ⟨u,rfl⟩ := Base.exists_root q p h
  exact ⟨(scale p i)⁻¹ * u,by rw [μ,mul_inv_cancel_left₀ (scale_ne p i)]⟩

lemma mu_pow (a : k) (n : ℕ) : μ p i a ^ n = μ p i ((n : k) * a) := by
  rw [μ,μ,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_left_comm]

def Represents (z : G → G → U) (w : G → G → k) : Prop :=
  ∃ b : G → U, IsLocallyConstant b ∧
    ∀ g h, z g h = μ p i (w g h) * coboundary (action q) b g h

theorem represents (w : G → G → k) : Represents p i (fun g h => μ p i (w g h)) w :=
  ⟨1,IsLocallyConstant.const _,by simp [coboundary]⟩

theorem change_of_rep (z : G → G → U) (w : G → G → k)
    (c : G → U) (lc : IsLocallyConstant c) :
    Represents p i (fun g h => z g h * coboundary (action q) c g h) w ↔
      Represents p i z w := by
  constructor
  · rintro ⟨b,hb,e⟩
    refine ⟨b/c,hb.div lc,fun g h => ?_⟩
    have hm := e g h
    simp only [coboundary,Pi.div_apply,map_div,div_mul_div_comm,div_div_div_comm] at hm ⊢
    rw [← mul_div_assoc,← hm,mul_div_cancel_right]
  · rintro ⟨b,hb,e⟩
    refine ⟨b*c,hb.mul lc,fun g h => ?_⟩
    dsimp only
    rw [e,mul_assoc]
    simp only [coboundary,Pi.mul_apply,map_mul,div_mul_div_comm,mul_mul_mul_comm]

variable {p}
variable (ℓ : (GQp q → GQp q → ZMod p) →ₗ[ZMod p] ZMod p)
  (bd : ∀ b, IsLocallyConstant b → ℓ (s1 (Curve.localScalar p q) b) = 0)

include bd in
theorem value_unique {z : G → G → U} {w w' : G → G → k}
    (hw : Represents p i z w) (hw' : Represents p i z w') : ℓ w = ℓ w' := by
  obtain ⟨b,hb,h⟩ := hw
  obtain ⟨c,hc,h'⟩ := hw'
  have hit (g j : G) :
      (c/b) g * (Curve.atPrime p q).act g ((c/b) j) / (c/b) (g*j) =
        Base.root q p (scale p i * ((w - w') g j)) := by
    have e := (h g j).symm.trans (h' g j)
    change (c/b) g * action q g ((c/b) j) / (c/b) (g*j) = μ p i (w g j - w' g j)
    rw [← mu_div]
    simp only [coboundary,Pi.div_apply,map_div] at e ⊢
    apply Additive.ofMul.injective
    have eq := congrArg Additive.ofMul e
    have md (x y : U) : Additive.ofMul (x / y) = Additive.ofMul x - Additive.ofMul y := rfl
    have mm (x y : U) : Additive.ofMul (x * y) = Additive.ofMul x + Additive.ofMul y := rfl
    simp only [md,mm] at eq ⊢
    rw [show Additive.ofMul (μ p i (w g j)) = _ from eq_sub_of_add_eq eq]
    abel
  obtain ⟨u,hu,e⟩ := (Curve.atPrime p q).descend_unit _ (hc.div hb)
    (fun g j => scale p i * ((w-w') g j)) hit
  have eq : s1 (Curve.localScalar p q) (fun g => (scale p i)⁻¹ * u g) = w-w' := by
    funext g j
    change Curve.localScalar p q g * ((scale p i)⁻¹ * u j) -
      (scale p i)⁻¹ * u (g*j) + (scale p i)⁻¹ * u g = _
    erw [Curve.scalar_at p q g,mul_left_comm,← mul_sub,← mul_add]
    exact (congrArg ((scale p i)⁻¹ * ·) (e g j)).trans (inv_mul_cancel_left₀ (scale_ne p i) _)
  have ez := bd _ (hu.comp ((scale p i)⁻¹ * ·))
  change ℓ (s1 _ (fun g => (scale p i)⁻¹ * u g)) = 0 at ez
  exact sub_eq_zero.mp ((map_sub ℓ w w').symm.trans ((congrArg ℓ eq).symm.trans ez))


def value (z : G → G → U) : k :=
  if h : ∃ w, Represents p i z w then ℓ h.choose else 0

include bd in
theorem value_eq {z : G → G → U} {w : G → G → k} (hw : Represents p i z w) :
    value i ℓ z = ℓ w := by
  have h : ∃ w, Represents p i z w := ⟨_,hw⟩
  rw [value,dite_eq_left h]
  exact value_unique i ℓ bd h.choose_spec hw

include bd in
theorem value_classes (z : G → G → U) (b : G → U) (hb : IsLocallyConstant b) :
    value i ℓ (fun g h => z g h * coboundary (action q) b g h) = value i ℓ z := by
  by_cases hs : ∃ w, Represents p i z w
  · obtain ⟨w,hw⟩ := hs
    rw [value_eq i ℓ bd hw,value_eq i ℓ bd ((change_of_rep p i z w b hb).mpr hw)]
  · have hn : ¬∃ w, Represents p i (fun g h => z g h * coboundary (action q) b g h) w :=
      fun ⟨w,hw⟩ => hs ⟨w,(change_of_rep p i z w b hb).mp hw⟩
    rw [value,dite_eq_right hn,value,dite_eq_right hs]

end ECPoints.Global.Prime.Excision.Marked.Brauer

#print axioms ECPoints.Global.Prime.Excision.Marked.Brauer.value_eq
#print axioms ECPoints.Global.Prime.Excision.Marked.Brauer.value_classes
