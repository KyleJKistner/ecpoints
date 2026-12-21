import Bridge.PowerLocalBoxCandidates
import Bridge.PowerLocalPivot
import Bridge.HaarFiniteInertiaRead

/-!
# Reading the candidate set on genuine characters

A tame sample specifies the character on inertia away from the excluded
set. Both assembled characters and the original marked characters on
their reduced coordinates satisfy this condition.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7300
namespace ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Global.NorthBridge
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y X : ℝ}

structure Reads (x : Sample G S Y) (f : GQ →* G) : Prop where
  lc : IsLocallyConstant f
  value : ∀ q ∉ S, ECPoints.Conductor.HaarFinite.Tame.read f q = Split.value x q

theorem reads_assemble (x : Sample G S Y) : Reads x (assemble x) := by
  refine ⟨assemble_lc x, fun q _ => ?_⟩
  by_cases h : q.val ∈ x.1.val.primeFactors
  · exact (assemble_read x ⟨q.val, h⟩).trans (Split.value_factor x ⟨q.val,h⟩).symm
  · rw [Split.value, dite_eq_right h]
    exact assemble_off x h (lift_mem q)

theorem reads_reduced {p : Nat.Primes} {n : ℕ} (T : PrimeSet) (c : Coordinates p n G X) :
    Reads (reduced T c) (realize c).val :=
  ⟨(realize c).property.1, fun _ h => (reduced_read T c h).symm⟩

theorem reads_marked (p : Nat.Primes) (T : PrimeSet) (hp : 3 ≤ p.val)
    (hG : IsPGroup p.val G) (φ : ↥(MarkedSpace G X)) :
    Reads (reduced T (markedCoordinates p hp hG φ)) φ.val.val := by
  have h := reads_reduced T (markedCoordinates p hp hG φ)
  rw [realize_marked] at h
  exact h

variable (p : Nat.Primes) (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
  {x : Sample G S Y} {f : GQ →* G} {q : Nat.Primes}

omit [Fintype G] in
theorem ramified_iff_image_ne_bot :
    MarkedData.ramified q (ℓ.comp f) ↔ inertiaImage p k (ℓ.comp f) q ≠ ⊥ := by
  constructor
  · rintro ⟨i, hi, he⟩ hb
    exact he (Subgroup.mem_bot.mp (hb.le (show (ℓ.comp f).comp (loc q) i ∈
      inertiaImage p k (ℓ.comp f) q from ⟨i, hi, rfl⟩)))
  · intro h
    by_contra hn
    apply h
    rw [eq_bot_iff]
    rintro _ ⟨i, hi, rfl⟩
    exact Subgroup.mem_bot.mpr (by_contra fun he => hn ⟨i, hi, he⟩)

namespace Reads
variable (h : Reads x f) (hG : IsPGroup p.val G)
include h hG

theorem image (hp : p ∈ S) (hq : q ∉ S) :
    inertiaImage p k (ℓ.comp f) q = (Subgroup.zpowers (Split.value x q)).map ℓ := by
  have hne : q ≠ p := fun e => hq (e.symm ▸ hp)
  rw [← h.value q hq, ← inertia_eq_zpowers_read p q hne hG f h.lc, Subgroup.map_map]
  rfl

theorem size (hp : p ∈ S) (hq : q ∉ S) :
    Nat.card (inertiaImage p k (ℓ.comp f) q) =
      p.val ^ Pivot.degree p k ℓ (Subgroup.zpowers (Split.value x q)) := by
  rw [h.image p k ℓ hG hp hq, Pivot.card_map]

theorem active_iff (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hbad : ∀ r, MarkedData.bad E p r → r ∈ S) (hq : q ∉ S) :
    q ∈ MarkedData.active E p (ℓ.comp f) ↔ q ∈ candidates (localWidth E p) ℓ x := by
  have hg : ¬MarkedData.bad E p q := fun hb => hq (hbad q hb)
  change (¬MarkedData.bad E p q ∧ MarkedData.ramified q (ℓ.comp f) ∧
    0 < localWidth E p q) ↔ _
  rw [mem_candidates, ramified_iff_image_ne_bot p k ℓ, h.image p k ℓ hG
    (hbad p (Or.inl rfl)) hq, MonoidHom.map_zpowers]
  simp only [hg, not_false_eq_true, true_and, ne_eq, Subgroup.zpowers_eq_bot, and_comm]

end Reads
end ECPoints.PowerLocal.Box
