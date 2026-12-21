import Bridge.HaarFiniteProfile
import Bridge.NorthAdmissible

/-!
# Local profiles for the archived paired-prime switches

Translate the fixed-vector definition of Quiet to the width in Statement.
On the actual restricted Galois group use Pairs.total_loc and other_inertia.
No additional matching or support hypotheses on the mark characters are
required beyond those already in Pairs.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7200

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open ECPoints.Global ECPoints.Global.Arithmetic ECPoints.Global.NorthBridge
open ECPoints.Statement ECPoints.Curve Additive
open Selmer.SwitchRing.Frame.Arithmetic
open scoped Classical ECPoints.Tate Topology
open Selmer.Primitive

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p q : Nat.Primes} {k : ℕ}

theorem width_zero_of_quiet (h : Quiet E p q) : localWidth E p q = 0 :=
  MarkedData.quiet_width E p h

theorem quiet_iff_width_zero :
    Quiet E p q ↔ ¬IsBadPrime E p q ∧ localWidth E p q = 0 := by
  constructor
  · intro h
    exact ⟨fun hb => (Or.resolve_left hb h.away) h.good, width_zero_of_quiet h⟩
  · rintro ⟨hg, hw⟩
    exact PrimeSwitch.quiet_of_width p E (fun h => hg (Or.inl h))
      (Classical.byContradiction fun h => hg (Or.inr h)) hw

/-- The archive's profile package can produce the locked dependent structure. -/
def statementProfile (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    MarkedData.Package E p (Multiplicative (ZMod (p.val ^ (k + 1)))) (LocalProfile E p k) :=
  fun a f => ⟨a, f⟩

theorem profileOf_eq_archive (χ : ProfileChar p k) :
    profileOf E p k χ = MarkedData.profile E p (statementProfile E p k) χ := rfl

variable {t : Set Nat.Primes} {I : Type} (B : Pairs E p t I)
    (χ : Additive (GKS (supQ t)) →+ Fin p.val) [Fintype I]
    (a : Fin p.val →+ ZMod (p.val ^ (k + 1)))

/-- Read the specialized additive character on the absolute Galois group
using any fixed coefficient homomorphism into the target cyclic group. -/
def northSpecialization (e : I → Fin p.val) : ProfileChar p k where
  toFun g := Multiplicative.ofAdd
    (a (total (B.base χ) B.delta e (ofMul (π B.support g))))
  map_one' := by simp
  map_mul' x y := by simp

theorem northSpecialization_loc (e : I → Fin p.val) (q : Nat.Primes) (g : North.GLoc q) :
    northSpecialization B χ a e (North.loc q g) =
    Multiplicative.ofAdd (a (total (B.base χ) B.delta e
      (ofMul (Prime.loc point B.support q g)))) := by
  simp only [northSpecialization, MonoidHom.coe_mk, OneHom.coe_mk, loc_square]

/-- An active place cannot be a new silent prime or a prime outside
both supports. This applies to every specialization. -/
theorem north_active_subset (e : I → Fin p.val) :
    (profileOf E p k (northSpecialization B χ a e)).active ⊆ t := by
  rintro q ⟨_, ⟨g, hg, hn⟩, hw⟩
  have hu : q ∉ B.selected :=
    fun hq => hw.ne' (width_zero_of_quiet (B.selected_quiet q hq))
  by_contra ht
  apply hn
  change northSpecialization B χ a e (North.loc q g) = 1
  rw [northSpecialization_loc, B.other_inertia χ e hu hg, Pairs.old_inertia χ ht hg,
    map_zero]
  rfl

/-- Provided the initial support includes the bad places, the full
profile is identical across all specializations of the same pairs. -/
theorem north_profile_eq (hbad : ∀ q, IsBadPrime E p q → q ∈ t) (e e' : I → Fin p.val) :
    profileOf E p k (northSpecialization B χ a e) =
      profileOf E p k (northSpecialization B χ a e') := by
  apply profileOf_eq_of_width_zero E (U := B.selected)
    (fun q hq => width_zero_of_quiet (B.selected_quiet q hq))
  · intro q hq g hg
    rw [northSpecialization_loc, northSpecialization_loc, B.other_inertia χ e hq hg,
      B.other_inertia χ e' hq hg]
  · intro q hq g
    have ht : q ∈ t := hq.elim (fun h => north_active_subset B χ a e' h) (hbad q)
    rw [northSpecialization_loc, northSpecialization_loc, B.total_loc χ e ht,
      B.total_loc χ e' ht]

/-- Direct specialization of the archived level-p profile identity. -/
theorem north_level_profile_eq (e e' : I → Fin p.val) (hp : p ∈ t)
    (good : ∀ q ∉ t, Ramification.Good E q) :
    profileOf E p 0 (B.level χ e) = profileOf E p 0 (B.level χ e') := by
  rw [profileOf_eq_archive, profileOf_eq_archive]
  exact B.profile_equal χ e e' hp good (statementProfile E p 0)

/-- Direct comparison to an absolute baseline, for the signed switch construction. -/
theorem north_changed_profile_eq (α : Additive North.GQ →+ Fin p.val)
    (lc : LC₁ (𝓝) (fun g => α (ofMul g)))
    (C : Pairs E p (PrimeSwitch.retained p α E) I) (i : I) (e : I → Fin p.val) :
    profileOf E p 0 (PrimeSwitch.level p (PrimeSwitch.changed α C e)) =
      profileOf E p 0 (PrimeSwitch.level p α) := by
  rw [profileOf_eq_archive, profileOf_eq_archive]
  exact PrimeSwitch.same_profile α lc C i e (statementProfile E p 0)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.quiet_iff_width_zero
#print axioms ECPoints.Conductor.HaarFinite.north_active_subset
#print axioms ECPoints.Conductor.HaarFinite.north_profile_eq

#print axioms ECPoints.Conductor.HaarFinite.profileOf_eq_archive
#print axioms ECPoints.Conductor.HaarFinite.north_level_profile_eq
#print axioms ECPoints.Conductor.HaarFinite.north_changed_profile_eq
