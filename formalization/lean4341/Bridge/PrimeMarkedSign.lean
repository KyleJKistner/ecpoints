import Bridge.PrimeMarkedCup
import Bridge.NorthKummerMarks
import Bridge.NorthMatchedPrimes
import Selmer.KummerActionMarks

/-!
# Comparing the marked coordinates with the actual rational Frobenius

The local scalar in the bridge evaluates Kummer followed by arithmetic
degree positively. The archived calculation has degree first. We change
the root identifying the p-th roots of unity with the prime field once.
This negates both radical exponents and the corresponding marked
characters. Neither the scalar invariant nor North's convention changes.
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

include hpq in
theorem trivial_cycl (g : GQp q) : North.cycl₁ p (North.loc q g) = 1 := by
  have c := (North.continuous_cycl₁ p).comp (North.continuous_loc q)
  obtain ⟨n,i,hi,h⟩ := Curve.north_generates q g _
    (c.continuousAt (isOpen_discrete {North.cycl₁ p (North.loc q g)} |>.mem_nhds rfl))
  have eq : North.cycl₁ p (North.loc q (North.frob q ^ n * i)) =
      North.cycl₁ p (North.loc q g) := h
  have inert : North.cycl₁ p (North.loc q i) = 1 := by
    rw [← absolute_modCyc,absolute_loc]
    rw [Curve.local_inertia_eq] at hi
    exact modCyc_inertia (point q) hi (Mark.away hpq)
  have fr : North.cycl₁ p (North.loc q (North.frob q)) = 1 :=
    (split_iff p (Mark.distinct hpq).symm).mpr hpq
  rw [← eq,map_mul,map_mul,map_pow,map_pow,inert,fr,one_pow,mul_one]

include hpq in
theorem trivial_at (e : Embeddings) (hp : p ∈ s) (g : GQp q) : character hp (loc e s q g) = 1 := by
  erw [agree,← Curve.scalar_at p q g]
  change (North.cycl₁ p (North.loc q g)).val = 1
  rw [trivial_cycl hpq]
  rfl

include hpq in
theorem fixed (e : Embeddings) (g : GQp q) (a : ZMod p) :
    resQ (e q) g (tateChar p a) = tateChar p a := by
  have h : modCyc p (resQ (e q) g) = 1 := by
    let u := NorthBridge.shift q (e q)
    have hi : North.cycl₁ p (u⁻¹ * North.loc q g * u) = 1 := by
      rw [map_mul,map_mul,map_inv,trivial_cycl hpq,mul_one,inv_mul_cancel]
    exact (congrArg (modCyc p) (shifted_loc q (e q) g).symm).trans
      ((absolute_modCyc p _).trans hi)
  rw [gal_tateChar,h,Units.val_one,one_mul]

theorem root_prime (p q : Nat.Primes) :
    CFT.Kummer.root p.val (primeUnit q) ^ p.val = (q.val : qbar) :=
  (CFT.Kummer.root_pow _).trans (map_natCast (inclQbar Bottom) q.val)

include hpq in
theorem local_ratio (e : Embeddings) {x : qbar} (hx : x ^ p.val = (q.val : qbar)) (g : GQp q) :
    resQ (e q) g x / x = tateChar p (kummer e p q g) := by
  rw [kummer,Kummer.char_eq,CFT.Kummer.value]
  exact CFT.Kummer.ratio_eq (isPrimitiveRoot_tateRoot p.val)
    (resQ (e q) g).toRingEquiv.toRingHom (fixed hpq e g 1)
    (CFT.Kummer.root_ne (primeUnit q)) (hx.trans (root_prime p q).symm)

include hpq in
theorem frob_ratio {x : qbar} (hx : x ^ p.val = (v.val : qbar)) (hv : v ≠ q) :
    absolute (Frob q) x / x = tateChar p (Mark.north hpq (Frob v)).toAdd := by
  obtain ⟨u,rfl⟩ := closure.surjective x
  have hu : u ^ p.val = (v.val : North.QB) := by
    apply closure.injective
    rwa [map_pow,map_natCast]
  have hn : closure u ≠ 0 := (map_ne_zero closure).mpr (Mark.radical_ne hu)
  rw [absolute_apply,Mark.frob_on_root hpq hu hv,map_mul,map_pow,closure_zeta,
    mul_div_cancel_right₀ _ hn,← tateChar_natCast,ZMod.natCast_zmod_val]

section Roots
variable {F : Type} [Field F] [CharZero F]

/-- The p-th root used to identify exponents in both local and global records. -/
def roots (p : Nat.Primes) (u : F) (power : u ^ p.val = 1) (ne : u ≠ 1) :
    Roots (ZMod p) F where
  p := p.val
  char n := ZMod.natCast_eq_zero_iff n _
  rep a := ⟨a.val,ZMod.natCast_zmod_val a⟩
  prime_to := Nat.cast_ne_zero.mpr p.property.ne_zero
  u := u
  power := power
  nontrivial := ne

variable {P : Type} [Field P] (D : Roots (ZMod p) F) (j : F →+* P) (i : qbar →+* P)

omit [CharZero F] in
theorem sign (hu : j D.u = i (tateChar p (-1))) (a : ZMod p) :
    j (D.ζ a) = i (tateChar p (-a)) := by
  rw [← ZMod.natCast_zmod_val a,D.nat,map_pow,hu,← map_pow,← AddChar.map_nsmul_eq_pow,
    nsmul_eq_mul,mul_neg_one]

theorem inverse_ne (p : Nat.Primes) : tateChar p (-1) ≠ 1 :=
  fun e => neg_ne_zero.mpr one_ne_zero (injective_tateChar p (e.trans
    (AddChar.map_zero_eq_one _).symm))

end Roots

section Action
variable {F Γ : Type} [Field F] [Group Γ] {D : Roots (ZMod p) F}
  (L : Γ →* (F →+* F)) (j : F →+* qbar) (dp : D.p = p.val)
  (hu : j D.u = tateChar p (-1))

include dp hu hpq in
theorem exponent_frob (X : Radical D v.val) (hv : v ≠ q) (g : Γ)
    (act : j (L g X.α) = absolute (Frob q) (j X.α)) :
    X.exponent L g = -(Mark.north hpq (Frob v)).toAdd := by
  apply neg_injective
  apply injective_tateChar p
  have hx : (j X.α)^p.val = (v.val : qbar) := by
    have h := X.power
    rw [dp] at h
    rw [← map_pow,h,map_natCast]
  rw [neg_neg,← frob_ratio hpq hx hv,← act]
  exact ((sign D j (RingHom.id qbar) hu _).symm.trans
    ((congrArg j (X.action L g)).trans (map_div₀ j _ _)))

include dp hu hpq in
theorem exponent_local (e : Embeddings) (X : Radical D q.val) (a : GQp q) (g : Γ)
    (act : j (L g X.α) = resQ (e q) a (j X.α)) :
    X.exponent L g = -kummer e p q a := by
  apply neg_injective
  apply injective_tateChar p
  have hx : (j X.α)^p.val = (q.val : qbar) := by
    have h := X.power
    rw [dp] at h
    rw [← map_pow,h,map_natCast]
  rw [neg_neg,← local_ratio hpq e hx a,← act]
  exact ((sign D j (RingHom.id qbar) hu _).symm.trans
    ((congrArg j (X.action L g)).trans (map_div₀ j _ _)))

include dp hu in
theorem local_value (e : Embeddings) (M : Marks s) (hp : p ∈ s) (odd : 2 < p.val) [Fintype s]
    (w : s) (split : p.val ∣ w.val.val - 1)
    (X : Radical D w.val.val) (r : GQp w.val → Γ)
    (act : ∀ a, j (L (r a) X.α) = resQ (e w.val) a (j X.α)) :
    (normalized e M hp odd).inv w
      (fun g h => (reading p w.val).ψ g * X.exponent L (r h)) = 1 := by
  simp only [fun a => exponent_local split L j dp hu e X a (r a) (act a)]
  exact reverse_negative e M hp odd w (trivial_at split e hp)

end Action

theorem negative_eta (g : North.GQ) :
    ZMod.finEquiv p (Mark.eta hpq (-1) (.ofMul g)) = -(Mark.north hpq g).toAdd := by
  rw [Mark.eta_value,Units.val_neg,Units.val_one,neg_one_mul]

end ECPoints.Global.Prime.Excision.Marked

#print axioms ECPoints.Global.Prime.Excision.Marked.exponent_frob
#print axioms ECPoints.Global.Prime.Excision.Marked.local_value
#print axioms ECPoints.Global.Prime.Excision.Marked.negative_eta
