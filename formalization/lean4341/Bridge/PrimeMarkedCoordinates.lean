import Bridge.PrimeMarkedSign
import Selmer.MarkedMatching

/-!
# The actual character determined by a marked reduction

For the canonical embedding the finite character in the archived
mixed calculation is minus the North character. A conjugate embedding
changes its coefficient by the inverse cyclotomic character. Every
unit coefficient occurs in this way, including the one in a given
matched pair. Radical exponents at Frobenius transform identically.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}


open ECPoints.Global.NorthBridge Selmer.KummerAction
variable {q v : Nat.Primes} (hpq : p.val ∣ q.val - 1)

def orientation (p : Nat.Primes) (a : North.GQ) : (ZMod p)ˣ := -(North.cycl₁ p a)⁻¹

theorem orientation_onto (p : Nat.Primes) : Surjective (orientation p) := by
  intro b
  obtain ⟨g,_,h⟩ := North.cycl₁_onto_inertia p (-b)⁻¹
  exact ⟨North.loc p g, by rw [orientation,h,inv_inv,neg_neg]⟩

theorem orientation_one (p : Nat.Primes) : orientation p 1 = -1 := by
  rw [orientation,map_one,inv_one]

def embedding (q : Nat.Primes) (a : North.GQ) : qbar →+* Qpbar q :=
  (point q).comp (absolute a).toRingHom

theorem embed_character (a : North.GQ) (t : ZMod p) :
    absolute a (tateChar p (-((orientation p a).val * t))) = tateChar p t := by
  rw [gal_tateChar,absolute_modCyc,orientation,Units.val_neg,neg_mul,neg_neg,
    ← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]

theorem embed_small (q : Nat.Primes) (a : North.GQ) (t : ZMod p) :
    North.small q (embedding q a (tateChar p (-((orientation p a).val * t)))) =
      Mark.root p q ^ t.val := by
  change North.small q (point q (absolute a (tateChar p _))) = _
  erw [embed_character,← ZMod.natCast_zmod_val t,tateChar_natCast,map_pow,point_tateRoot,
    North.small_pow,ZMod.natCast_zmod_val]
  rfl

include hpq in
theorem shifted_ratio (a : North.GQ) {x : qbar} (hx : x ^ p.val = (v.val : qbar))
    (hv : v ≠ q) :
    resQ (embedding q a) (North.frob q) x / x =
      tateChar p (-((orientation p a).val * (Mark.north hpq (Frob v)).toAdd)) := by
  apply (absolute a).injective
  have ht : absolute a x ^ p.val = (v.val : qbar) := by rw [← map_pow,hx,map_natCast]
  have hfr : resQ (embedding q a) (North.frob q) =
      (absolute a)⁻¹ * absolute (Frob q) * absolute a := by
    simpa only [embedding,Frob,absolute_loc] using
      resQ_pre (point q) (absolute a) (North.frob q)
  rw [embed_character,← frob_ratio hpq ht hv,map_div₀,hfr,← AlgEquiv.mul_apply,
    ← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,AlgEquiv.mul_apply]

section Record
variable {F Γ S : Type} [Field F] [Group Γ] {D : Roots (ZMod p) F}
  {L : Γ →* (F →+* F)} {A : Sites Γ S} {w : S}
  (j : F →+* qbar) (dp : D.p = p.val) (hu : j D.u = tateChar p (-1))
  (a : North.GQ)

include dp hu hpq in
theorem shifted_exponent (X : Radical D v.val) (hv : v ≠ q) (g : Γ)
    (act : j (L g X.α) = resQ (embedding q a) (North.frob q) (j X.α)) :
    X.exponent L g =
      ZMod.finEquiv p (Mark.eta hpq (orientation p a) (.ofMul (Frob v))) := by
  apply neg_injective
  apply injective_tateChar p
  have hx : (j X.α)^p.val = (v.val : qbar) := by
    have h := X.power
    rw [dp] at h
    rw [← map_pow,h,map_natCast]
  rw [Mark.eta_value,← shifted_ratio hpq a hx hv,← act]
  exact ((sign D j (RingHom.id qbar) hu _).symm.trans
    ((congrArg j (X.action L g)).trans (map_div₀ j _ _)))

variable (M : MarkedRoot D q.val) (C : KummerAction.Site D L A w q.val)

theorem cyclotomic (g : North.GQ) (u : Γ) (act : j (L u M.x) = absolute g (j M.x)) :
    L u M.x = M.x ^ (North.cycl₁ q g).val.val := by
  apply j.injective
  rw [act,map_pow]
  obtain ⟨x,hx⟩ := closure.surjective (j M.x)
  have hp : x ^ q.val = 1 := by
    apply closure.injective
    rw [map_pow,hx,← map_pow,M.power,map_one,map_one]
  rw [← hx,absolute_apply,North.cycl₁_pow q g hp,map_pow]

include dp hpq in
theorem size : C.e = Mark.degree p q := by
  apply Nat.eq_of_mul_eq_mul_right p.property.pos
  have h := C.qeq
  rw [dp] at h
  rw [Mark.size hpq]
  omega

include dp hu hpq in
theorem actual_eta (r : C.K →+* North.kL q)
    (red : ∀ x : C.J.B, r (C.J.red x) = North.small q (embedding q a (j x.val)))
    (g : North.GQ) (u : Γ) (act : j (L u M.x) = absolute g (j M.x)) :
    (M.η C).ψ u = ZMod.finEquiv p (Mark.eta hpq (orientation p a) (.ofMul g)) := by
  apply C.J.redζ_injective
  apply r.injective
  rw [M.digit C u (cyclotomic j M g u act),Mark.eta_value,Reduction.redζ,red,
    Reduction.zeta_val,sign D j (RingHom.id qbar) hu]
  change _ = North.small q (embedding q a (tateChar p _))
  rw [embed_small,Mark.marking,Mark.symbol,map_pow,map_natCast,size hpq dp C]
  have he := map_natCast (algebraMap (ZMod q) (North.kL q)) (North.cycl₁ q g).val.val
  rw [ZMod.natCast_zmod_val] at he
  rw [he]

end Record
end ECPoints.Global.Prime.Excision.Marked

#print axioms ECPoints.Global.Prime.Excision.Marked.shifted_exponent
#print axioms ECPoints.Global.Prime.Excision.Marked.actual_eta
#print axioms ECPoints.Global.Prime.Excision.Marked.orientation_onto
