import Bridge.HaarFiniteFrobenius
import Bridge.HaarFiniteBoxes

/-!
# The profile on a paired box is determined before switching

Use an outside character and one factor per position. The factors ramify
only at their own width-zero good prime. The finite label of a factor
need only determine its projected Frobenius values on the retained places
of the outside character. No independence of labels is used.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6400

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Global.NorthBridge
open Selmer Selmer.Boxes
open scoped Classical

variable {p : Nat.Primes} {k : ℕ} {G : Type} [CommGroup G] [Fintype G]
  {D : Type} {I : D → Type} {X L : (d : D) → I d → Type}
  [∀ d, Fintype (I d)]

/-- Pointwise arithmetic data for the actual projected marking on each box. -/
structure ProfileFactors (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
    (v : ∀ d i, X d i → L d i) (mark : Draw X → MarkedExt G) where
  outside : D → ProfileChar p k
  factor : ∀ d i, X d i → ProfileChar p k
  prime : ∀ d i, X d i → Nat.Primes
  expansion : ∀ (d : D) (x : ∀ i, X d i) g,
    ℓ ((mark ⟨d, x⟩).1 g) = outside d g * ∏ i, factor d i (x i) g
  quiet : ∀ d i a, Quiet E p (prime d i a)
  unramified : ∀ d i a q, q ≠ prime d i a → ∀ g ∈ inertia q, factor d i a (loc q g) = 1
  matched : ∀ d i a b, v d i a = v d i b →
    ∀ q, q ∈ (profileOf E p k (outside d)).active ∨ IsBadPrime E p q →
      factor d i a (loc q (frob q)) = factor d i b (loc q (frob q))

namespace ProfileFactors

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))}
    {v : ∀ d i, X d i → L d i} {mark : Draw X → MarkedExt G}
    (F : ProfileFactors E ℓ v mark)

theorem outside_inertia (d : D) (x : ∀ i, X d i)
    (q : Nat.Primes) (hq : IsBadPrime E p q ∨ 0 < localWidth E p q)
    (g : GLoc q) (hg : g ∈ inertia q) :
    ℓ ((mark ⟨d, x⟩).1 (loc q g)) = F.outside d (loc q g) := by
  rw [F.expansion, Finset.prod_eq_one, mul_one]
  intro i _
  refine F.unramified d i (x i) q ?_ g hg
  rintro rfl
  obtain ⟨ha, hw⟩ := quiet_iff_width_zero.mp (F.quiet d i (x i))
  exact hq.elim ha (fun ht => ht.ne' hw)

/-- The active places can already be selected using the outside character. -/
theorem active_eq_outside (d : D) (x : ∀ i, X d i) :
    (profileOf E p k (ℓ.comp (mark ⟨d, x⟩).1)).active =
      (profileOf E p k (F.outside d)).active := by
  ext q
  have he (hw : 0 < localWidth E p q) :
      IsRamifiedAt q (ℓ.comp (mark ⟨d, x⟩).1) ↔ IsRamifiedAt q (F.outside d) :=
    ramified_iff_of_inertia (F.outside_inertia d x q (Or.inr hw))
  exact ⟨fun h => ⟨h.1, (he h.2.2).mp h.2.1, h.2.2⟩,
    fun h => ⟨h.1, (he h.2.2).mpr h.2.1, h.2.2⟩⟩

include F in
theorem profile_eq (d : D) (x y : ∀ i, X d i) (hv : ∀ i, v d i (x i) = v d i (y i)) :
    profileOf E p k (ℓ.comp (mark ⟨d, x⟩).1) =
      profileOf E p k (ℓ.comp (mark ⟨d, y⟩).1) := by
  apply marked_profile_eq_of_labels E ℓ
  · intro q hq g hg
    exact (F.outside_inertia d x q hq g hg).trans (F.outside_inertia d y q hq g hg).symm
  · intro q hq
    rw [F.active_eq_outside] at hq
    rw [F.expansion, F.expansion]
    exact congrArg (F.outside d (loc q (frob q)) * ·) (Finset.prod_congr rfl
      fun i _ => F.matched d i (x i) (y i) (hv i) q hq)

include F in
/-- For any choice of bits the original left draw supplies the common profile. -/
theorem choose_profile (s : ∀ d, (∀ i, L d i) → I d → Bool) (z : Pair v) :
    profileOf E p k (ℓ.comp (mark (choose v s z)).1) =
      profileOf E p k (ℓ.comp (mark (left v z)).1) := by
  apply F.profile_eq
  intro i
  exact (Exposure.pick (s z.1 z.2.1) z.2.2.1 z.2.2.2 i).property.trans
    (z.2.2.1 i).property.symm

end ProfileFactors
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.outside_inertia
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.active_eq_outside
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.profile_eq
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.choose_profile
