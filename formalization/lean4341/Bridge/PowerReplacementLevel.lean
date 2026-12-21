import Bridge.PowerReplacementWitness

/-!
# Distinct full and projected tame orders

For a cyclic subgroup of the marking group of order p^(h+1),
the admissible primes satisfy p^(h+1) ∣ q−1 even when the projected
order is only p^(n+1). The original split-count input is used at
the full level h. Labels and costs still use n.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support

namespace Split.Band
variable (J : Band) (h n : ℕ)

def narrow (J : Band) (p : Nat.Primes) (h : ℕ) : Band :=
  {J with primes := J.primes.filter (fun q => p.val^(h+1) ∣ q.val - 1)}

theorem narrow_mem (q : Nat.Primes) :
    q ∈ (J.narrow p h).primes ↔ q ∈ J.primes ∧ p.val^(h+1) ∣ q.val-1 :=
  Finset.mem_filter

variable (good : ∀ q ∈ J.primes, ¬ bad E p q) (le : n ≤ h)

include good le in
theorem narrow_eligible :
    (J.narrow p h).eligible (Split.lower E p n) = J.eligible (Split.lower E p h) := by
  ext q
  simp only [eligible,Finset.mem_filter,narrow_mem]
  by_cases hq : q ∈ J.primes
  · have ne : q ≠ p := fun e => good q hq (.inl e)
    have hg : Ramification.Good E q := by_contra fun h => good q hq (.inr h)
    rw [Split.lower_iff E p n q ne hg,Split.lower_iff E p h q ne hg]
    exact ⟨fun a => ⟨hq,a.2.1,a.1.2⟩,
      fun a => ⟨⟨hq,a.2.2⟩,a.2.1,(pow_dvd_pow p.val (Nat.succ_le_succ le)).trans a.2.2⟩⟩
  · simp [hq]

theorem by_eligible (K : IntermediateField ℚ QB) :
    J.mass K = ∑ q ∈ J.eligible K, J.ω q := by
  rw [mass,eligible,Finset.sum_filter]

include good le in
theorem narrow_mass :
    (J.narrow p h).mass (Split.lower E p n) = J.mass (Split.lower E p h) := by
  rw [by_eligible,by_eligible,J.narrow_eligible h n good le]
  rfl

def panel (J : Band) (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (d h n : ℕ) (small : n ≤ d) (le : n ≤ h)
    (good : ∀ q ∈ J.primes, ¬ bad E p q)
    (nn : ∀ q ∈ J.primes, 0 ≤ J.ω q)
    (positive : 0 < J.mass (Split.lower E p h)) : Panel E p d where
  n := n
  le := small
  band := J.narrow p h
  good q hq := good q (Finset.mem_filter.mp hq).1
  nonneg q hq := nn q (Finset.mem_filter.mp hq).1
  positive := by rw [J.narrow_mass h n good le]; exact positive

end Split.Band

namespace Panel
variable (B : Panel E p d) (J : Split.Band) (h : ℕ)
  (le : B.n ≤ h) (cut : B.band = J.narrow p h)
  (good : ∀ q ∈ J.primes, ¬ bad E p q)

include cut in
theorem full_mem (q : Nat.Primes) (hq : q ∈ B.band.primes) :
    q ∈ J.primes ∧ p.val^(h+1) ∣ q.val-1 := by
  rw [cut] at hq
  exact Finset.mem_filter.mp hq

include cut le good in
theorem full_reads : J.Reads (Split.lower E p h) B.q B.weight := by
  refine ⟨fun a => (B.full_mem J h cut _ (B.inside a)).1,?_⟩
  intro v hv
  have ne : v ≠ p := fun e => good v hv (.inl e)
  have hg : Ramification.Good E v := by_contra fun a => good v hv (.inr a)
  rw [Split.lower_iff E p h v ne hg]
  by_cases ha : p.val^(h+1) ∣ v.val-1
  · have hv' : v ∈ B.band.primes := by rw [cut,J.narrow_mem]; exact ⟨hv,ha⟩
    have small := (pow_dvd_pow p.val (Nat.succ_le_succ le)).trans ha
    have e : B.band.ω v = J.ω v := by rw [cut]; rfl
    rw [B.reads.atom v hv',e]
    simp [K,Split.lower_iff E p B.n v ne hg,small,ha]
  · have miss (a : B.X) : B.q a ≠ v :=
      fun e => ha (e ▸ (B.full_mem J h cut _ (B.inside a)).2)
    simp [miss,ha]

end Panel

namespace ArrayData
variable (A : ArrayData E p d m)

/-- The screening field and its original band before narrowing. -/
structure Levels where
  h : Fin m → ℕ
  band : Fin m → Split.Band
  le : ∀ i, (A.panel i).n ≤ h i
  cut : ∀ i, (A.panel i).band = (band i).narrow p (h i)
  good : ∀ i, ∀ q ∈ (band i).primes, ¬ bad E p q

namespace Levels
variable {A} (L : A.Levels)

theorem reads (i : Fin m) :
    (L.band i).Reads (Split.lower E p (L.h i)) (A.panel i).q (A.panel i).weight :=
  (A.panel i).full_reads (L.band i) (L.h i) (L.le i) (L.cut i) (L.good i)

theorem allowed (c : A.Core) (i : Fin m) :
    A.place c i ∈ (L.band i).primes ∧ p.val^(L.h i+1) ∣ (A.place c i).val-1 :=
  (A.panel i).full_mem _ _ (L.cut i) _ (Finset.mem_filter.mp (c.1 i).property).1

end Levels
end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Split.Band.panel
#print axioms ECPoints.PowerLocal.Replacement.Panel.full_reads
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.Levels.reads
