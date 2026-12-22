import Bridge.CommonHistoryAdaptiveMark

/-!
# Local agreement on every redraw, including failed attempts
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {I : Type}
  {S : PrimeSet} {X Y : ℝ} {p : Nat.Primes} {n : ℕ}


open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
open FrobeniusAverage
namespace Sites

open PairSchedule PairSchedule.Adaptive
open ECPoints.Global.RelativeVariety.Residues
open scoped ECPoints.Tate
variable {m l r : ℕ}
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (move : ℕ → Prop)

variable (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (a : ↥(MarkedSpace G X))
local notation "m₀" => markedCoordinates p hp hG a
local notation "x₀" => reduced T (m₀)
local notation "B₀" => retained E p (x₀)




variable (u : TrialSlots m l r ↪ ↥(occupied X (reduced T (markedCoordinates p hp hG a))))
local notation "S₀" => (Union.union (Singleton.singleton p) T : PrimeSet)
local notation "O₀" => tuple E p k ℓ move T hp hG a

local notation "C₀" => code E p k ℓ (B₀) move
variable (i : ↥(occupied X (reduced T (markedCoordinates p hp hG a))))
local notation "Z₀" => observed p T hp hG a i

theorem row_label (x : O₀) :
    (C₀) i.val (x i).val.1 (x i).val.2 = (C₀) i.val (Z₀).1 (Z₀).2 :=
  (mem_intervalPairs.mp (x i).property).2.2

theorem row_off (x : O₀) : (x i).val.1 ∉ (S₀) := by
  intro h
  have hl := (mem_intervalPairs.mp (x i).property).2.1
  rw [Tame.labels,ite_eq_left h] at hl
  exact Finset.notMem_empty _ hl

theorem rowFrob (x : O₀) (q : Nat.Primes) (hq : q ∈ (B₀)) :
    Adaptive.projection ℓ (x i).val (North.loc q (North.frob q)) =
    Adaptive.projection ℓ (Z₀) (North.loc q (North.frob q)) := by
  have aux (z : Nat.Primes × G) :
      Adaptive.projection ℓ z (North.loc q (North.frob q)) =
        tameReading p k ℓ (B₀) z ⟨q,hq⟩ := by
    unfold Adaptive.projection tameReading
    split <;> rfl
  have eq : tameReading p k ℓ (B₀) (x i).val = tameReading p k ℓ (B₀) (Z₀) :=
    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj
      (row_label E p k ℓ move T hp hG a i x)).2).2).1
  rw [aux,aux,eq]

theorem rowInertia (bad : ∀ v, IsBadPrime E p v → v ∈ (S₀))
    (x : O₀) (q : Nat.Primes) (hn : ¬Quiet E p q) (g : GLoc q) (hg : g ∈ inertia q) :
    Adaptive.projection ℓ (x i).val (North.loc q g) =
    Adaptive.projection ℓ (Z₀) (North.loc q g) := by
  have h := row_label E p k ℓ move T hp hG a i x
  by_cases hm : move i.val ∧ MarkedData.width E p (Z₀).1 = 0
  · have hw : MarkedData.width E p (x i).val.1 = 0 :=
      (Prod.mk.inj (Prod.mk.inj h).2).1.trans hm.2
    have aux (r : Nat.Primes) (ho : r ∉ (S₀)) (hr : MarkedData.width E p r = 0) :
        q ≠ r := by
      rintro rfl
      exact hn (quiet_iff_width_zero.mpr ⟨fun hb => ho (bad _ hb),hr⟩)
    have e := aux _ (row_off E p k ℓ move T hp hG a i x) hw
    have f : q ≠ (Z₀).1 := aux _ (occupant_outside p T hp hG a i) hm.2
    rw [← PatchingRow.projected, ← PatchingRow.projected,
      MonoidHom.comp_apply,MonoidHom.comp_apply,PatchingRow.raw_off _ _ e _ hg,
      PatchingRow.raw_off _ _ f _ hg]
  · have he : (x i).val = (Z₀) := frozen E p k ℓ (B₀) move hm h
    rw [he]

theorem rowRetained (bad : ∀ v, IsBadPrime E p v → v ∈ (S₀))
    (q : Nat.Primes) (hq : q ∈ (profileOf E p k (ℓ.comp a.val.val)).active ∨
      IsBadPrime E p q) : q ∈ (B₀) := by
  by_cases hs : q ∈ (S₀)
  · exact Finset.mem_union_left _ hs
  have ha := hq.resolve_right (fun h => hs (bad _ h))
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_,ha.2.2.ne'⟩)
  have h := (ramified_iff_image_ne_bot p k ℓ).mp ha.2.1
  rw [(reads_marked p T hp hG a).image p k ℓ hG
    (Finset.mem_union_left _ (Finset.mem_singleton_self _)) hs] at h
  by_contra he
  exact h (by rw [Split.value_off (x₀) he]; simp)

end Sites
end ECPoints.Exclusion.Pair
