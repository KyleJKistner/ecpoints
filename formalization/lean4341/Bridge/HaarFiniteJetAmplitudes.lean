import Bridge.HaarFiniteJetTame
import Bridge.PrimeMarkedDirection

/-!
# Recovering both prime amplitudes from an actual character

A residue character ramified at exactly two primes is the difference
of their marked prime characters. The two amplitudes can be chosen
simultaneously while leaving all other embeddings unchanged.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Global ECPoints.Global.Prime ECPoints.Global.NorthBridge
open ECPoints.Global.Prime.Excision.Marked.FieldModel
open scoped Classical

variable {p q a b : Nat.Primes} (split : p.val ∣ q.val - 1)

def orientedPrime (z : ZMod p.val) : GQ →* Multiplicative (ZMod p.val) :=
  Mark.north split ^ z.val

theorem orientedPrime_lc (z : ZMod p.val) :
    IsLocallyConstant (orientedPrime split z) :=
  (Mark.north_lc split).comp (fun x => x ^ z.val)

theorem orientedPrime_val (z : ZMod p.val) (g : GQ) :
    (orientedPrime split z g).toAdd = z * (Mark.north split g).toAdd := by
  rw [orientedPrime, MonoidHom.pow_apply, toAdd_pow, nsmul_eq_mul,
    ZMod.natCast_zmod_val]

theorem orientedPrime_own (z : ZMod p.val) :
    (orientedPrime split z (North.loc q (tau q))).toAdd = z := by
  rw [orientedPrime_val, Mark.own, mul_one]

theorem orientedPrime_away (z : ZMod p.val) {v : Nat.Primes} (hv : v ≠ q)
    (g : GLoc v) (hg : g ∈ inertia v) :
    orientedPrime split z (North.loc v g) = 1 := by
  rw [orientedPrime, MonoidHom.pow_apply, Mark.other split hv hg, one_pow]

variable (ha : a ≠ p) (hb : b ≠ p) (ne : a ≠ b) (sa : p.val ∣ a.val - 1)
  (sb : p.val ∣ b.val - 1) (f : GQ →* Multiplicative (ZMod p.val))
  (lc : IsLocallyConstant f)
  (outside : ∀ v, v ≠ a → v ≠ b → ∀ g ∈ inertia v, f (North.loc v g) = 1)

include ha hb ne lc outside in
theorem two_prime_character :
    f = orientedPrime sb (f (North.loc b (tau b))).toAdd /
      orientedPrime sa (-(f (North.loc a (tau a))).toAdd) := by
  let x := -(f (North.loc a (tau a))).toAdd
  let y := (f (North.loc b (tau b))).toAdd
  let ψ := orientedPrime sb y / orientedPrime sa x
  have hc : IsLocallyConstant ψ := (orientedPrime_lc sb y).div (orientedPrime_lc sa x)
  refine inertia_ext f ψ lc hc ?_
  intro v
  by_cases h : v = a
  · subst v
    apply tame_ext ha f ψ lc hc
    apply Multiplicative.toAdd.injective
    rw [show ψ = orientedPrime sb y / orientedPrime sa x from rfl, MonoidHom.div_apply, orientedPrime_away sb y ne _ (tau_mem a),
      one_div, toAdd_inv, orientedPrime_own, show x = -(f (North.loc a (tau a))).toAdd from rfl, neg_neg]
  by_cases h' : v = b
  · subst v
    apply tame_ext hb f ψ lc hc
    apply Multiplicative.toAdd.injective
    rw [show ψ = orientedPrime sb y / orientedPrime sa x from rfl, MonoidHom.div_apply,
      orientedPrime_away sa x ne.symm _ (tau_mem b), div_one, orientedPrime_own]
  intro g hg
  rw [outside v h h' g hg, show ψ = orientedPrime sb y / orientedPrime sa x from rfl, MonoidHom.div_apply,
    orientedPrime_away sb y h' g hg, orientedPrime_away sa x h g hg, div_one]

include ha hb ne lc outside in
theorem choose_amplitudes
    (left : ∃ i ∈ inertia a, f (North.loc a i) ≠ 1)
    (right : ∃ i ∈ inertia b, f (North.loc b i) ≠ 1) :
    ∃ e : Prime.Embeddings,
      (amplitude p e a).val = -(f (North.loc a (tau a))).toAdd ∧
      (amplitude p e b).val = (f (North.loc b (tau b))).toAdd ∧
      (∀ q, q ≠ a → q ≠ b → e q = point q) ∧
      ∀ g, (amplitude p e b).val * (Mark.north sb g).toAdd -
        (amplitude p e a).val * (Mark.north sa g).toAdd = (f g).toAdd := by
  let x := Units.mk0 (-(f (North.loc a (tau a))).toAdd)
    (neg_ne_zero.mpr (tame_ne ha f lc left))
  let y := Units.mk0 (f (North.loc b (tau b))).toAdd (tame_ne hb f lc right)
  obtain ⟨e, he, stay⟩ := with_amplitudes p {a, b} (fun q => if q = a then x else y)
  have he₀ : amplitude p e a = x :=
    (he a (Or.inl rfl)).trans (ite_eq_left rfl)
  have he₁ : amplitude p e b = y :=
    (he b (Or.inr rfl)).trans (ite_eq_right ne.symm)
  refine ⟨e, congrArg Units.val he₀, congrArg Units.val he₁,
    fun q h₀ h₁ => stay q (fun h => h.elim h₀ h₁), ?_⟩
  intro g
  have ht := DFunLike.congr_fun (two_prime_character ha hb ne sa sb f lc outside) g
  rw [MonoidHom.div_apply] at ht
  rw [he₀, he₁, ← orientedPrime_val, ← orientedPrime_val, ← toAdd_div]
  exact congrArg Multiplicative.toAdd ht.symm

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.two_prime_character
#print axioms ECPoints.Conductor.HaarFinite.choose_amplitudes
