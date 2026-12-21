import Bridge.PowerLocalCriterion
import Bridge.NorthDuality
import Bridge.NorthQuiet

/-!
# The projected character of a marked extension

Starting with a marking and a map to the cyclic group, construct one
finite support and a restricted character for all active primes. The
inertia image and Frobenius values are computed on the original marking.
Neither the marking's conductor nor a global character's surjectivity
enters the local calculation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 200000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL North Gal
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global.NorthBridge
open Selmer Primitive Filter
open scoped Matrix Topology ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ)
local notation "n" => p.val^(d+1)
local notation "C" => Multiplicative (ZMod (n))

abbrev encode : Fin (n) ≃ (C) :=
  (ZMod.finEquiv (n)).toEquiv.trans Multiplicative.ofAdd

abbrev cyclic : Multiplicative (Fin (n)) ≃* (C) :=
  AddEquiv.toMultiplicative (ZMod.finEquiv (n)).toAddEquiv

variable (α : North.GQ →* Multiplicative (ZMod (p.val^(d+1))))

/-- The actual inertia image in the projected cyclic quotient. -/
abbrev inertiaImage (q : Nat.Primes) := (inertia q).map (α.comp (North.loc q))

/-- One presentation for all primes, with the full projected character
identified on the absolute Galois group. -/
structure Presentation where
  s : Set Nat.Primes
  finite : s.Finite
  hp : p ∈ s
  good : ∀ q ∉ s, Ramification.Good E q
  M : Global.Prime.Marks s
  χ : Additive (GKS (supQ s)) →+ Fin (n)
  lc : LC₁ (𝓝) (fun g => χ (.ofMul g))
  agrees : ∀ g, encode p d (inflated p d χ (.ofMul g)) = α g

variable (odd : 3 ≤ p.val) (lcα : IsLocallyConstant α)

include lcα in
theorem exists_character {s : Set Nat.Primes} (hs : Unramified s α) :
    ∃ χ : Additive (GKS (supQ s)) →+ Fin (n),
      LC₁ (𝓝) (fun g => χ (.ofMul g)) ∧
      ∀ g, encode p d (inflated p d χ (.ofMul g)) = α g := by
  let β := (cyclic p d).symm.toMonoidHom.comp α
  have hβ : IsLocallyConstant β := lcα.comp (cyclic p d).symm
  have hu : Unramified s β := by
    intro q hq g hg
    rw [MonoidHom.comp_apply,hs q hq g hg,map_one]
  let χ := MonoidHom.toAdditiveLeft (factor β hβ hu)
  refine ⟨χ,(IsLocallyConstant.iff_eventually_eq _).mp (factor_lc β hβ hu),?_⟩
  intro g
  change cyclic p d (factor β hβ hu (π s g)) = _
  rw [factor_π]
  exact (cyclic p d).apply_symm_apply _

include odd lcα in
theorem exists_presentation : Nonempty (Presentation E p d α) := by
  let B := {q | ¬∀ g ∈ inertia q, α (North.loc q g) = 1}
  have hB : B.Finite := eventually_cofinite.mp (unramified_eventually α lcα)
  obtain ⟨s,hs,sub,hp,⟨M⟩,good⟩ := good_support E p odd hB
  have hu : Unramified s α := fun q hq => by_contra fun h => hq (sub h)
  obtain ⟨χ,lc,eq⟩ := exists_character p d α lcα hu
  exact ⟨⟨s,hs,hp,good,M,χ,lc,eq⟩⟩

include odd lcα in
theorem exists_quiet_presentation (hi : (Curve.residual E p).IsIrreducible) :
    ∃ D : Presentation E p d α, ∀ q ∈ markedSet D.M,
      Quiet E p q ∧ α (Frob q) = 1 ∧ q.val ≡ 1 [MOD (n)] := by
  obtain ⟨D⟩ := exists_presentation E p d α odd lcα
  obtain ⟨s,hs,sub,M,_,hq⟩ := append_marks E p odd hi α lcα D.finite (n) (pow_pos p.property.pos _)
  have hu : Unramified s α := by
    intro q h g hg
    rw [← D.agrees]
    change encode p d (D.χ (.ofMul (π D.s (North.loc q g)))) = _
    rw [π_inertia q (fun hy => h (sub hy)) g hg]
    change cyclic p d (Multiplicative.ofAdd (D.χ 0)) = 1
    rw [map_zero]
    exact map_one (cyclic p d)
  obtain ⟨χ,lc,eq⟩ := exists_character p d α lcα hu
  exact ⟨⟨s,hs,sub D.hp,fun q h => D.good q (fun hy => h (sub hy)),M,χ,lc,eq⟩,
    fun q h => (hq q h).2⟩

namespace Presentation
variable {E p d α} (D : Presentation E p d α) (q : Nat.Primes)

theorem active_iff :
    q ∈ MarkedData.active E p (projected p d D.χ) ↔ q ∈ MarkedData.active E p α := by
  have e (g : GLoc q) :
      (projected p d D.χ).comp (North.loc q) g = 1 ↔ α.comp (North.loc q) g = 1 := by
    rw [← (cyclic p d).injective.eq_iff,map_one]
    change encode p d (inflated p d D.χ (.ofMul (North.loc q g))) = _ ↔ _
    rw [D.agrees]
    rfl
  simp only [MarkedData.active,Set.mem_ofPred_eq,MarkedData.ramified,ne_eq,e]

omit [E.IsElliptic] in
theorem image_card :
    Nat.card (projectedInertia q (inflated p d D.χ)) = Nat.card (inertiaImage p d α q) := by
  apply Nat.card_congr
  refine (encode p d).subtypeEquiv ?_
  intro x
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g.toMul,hg,(D.agrees _).symm⟩
  · rintro ⟨g,hg,he⟩
    exact ⟨.ofMul g,hg,(encode p d).injective ((D.agrees _).trans he)⟩

private theorem fin_value (m : ℕ) [NeZero m] (x : Fin m) :
    x.val = (ZMod.finEquiv m x).val := by
  cases m with
  | zero => exact Fin.elim0 x
  | succ m => rfl

omit [E.IsElliptic] in
theorem label_eq (f : GLoc q) :
    (Higher.localChar p d D.χ q (.ofMul f)).val = (α (North.loc q f)).toAdd.val := by
  rw [← local_label,← D.agrees]
  let u := inflated p d D.χ (.ofMul (North.loc q f))
  change u.val = (ZMod.finEquiv (n) u).val
  exact fin_value _ _

include D in
theorem active_order (h : q ∈ MarkedData.active E p α) :
    ∃ k, 0 < k ∧ k ≤ d+1 ∧ Nat.card (inertiaImage p d α q) = p.val^k := by
  have hd := (projectedInertia q (inflated p d D.χ)).card_addSubgroup_dvd_card
  rw [Nat.card_fin] at hd
  obtain ⟨k,hk,hc⟩ := (Nat.dvd_prime_pow p.property).mp hd
  have hp := active_exponent E p d D.χ q ((D.active_iff q).mpr h) hc
  exact ⟨k,hp.1,hk,(D.image_card q).symm.trans hc⟩

end Presentation

variable {G : Type} [CommGroup G] (m : MarkedData.Shape G)
  (ℓ : G →* Multiplicative (ZMod (p.val^(d+1))))

include odd in
theorem marked_presentation : Nonempty (Presentation E p d (ℓ.comp m.val)) :=
  exists_presentation E p d _ odd ((MarkedData.lc m).comp ℓ)

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.marked_presentation
#print axioms ECPoints.PowerLocal.exists_quiet_presentation
#print axioms ECPoints.PowerLocal.Presentation.active_order
