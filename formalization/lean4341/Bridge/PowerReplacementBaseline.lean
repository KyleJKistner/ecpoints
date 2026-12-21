import Bridge.PowerReplacementConductorSupport

/-!
# A conductor baseline independent of the removed labels

Choose exactly the old active and bad primes. One can replace all
those Frobenius labels, so their placeholder value in the baseline
is arbitrary. The character and its support bound depend only on
the wild homomorphism and the retained tame factors.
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
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
namespace Removed
variable {G : Type} [CommGroup G] [Fintype G] {a : ℕ} {X : ℝ}
  (ℓ : G →* Sampling.Cyclic p (d+1)) (T : PrimeSet) (y : Tame.Coordinates p a G X)

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (odd : 3 ≤ p.val)

def assignment (odd : 3 ≤ p.val) : Assignment E p d where
  seed := baseline ℓ T y
  lc := lc ℓ T y
  kept := ((active_finite E p d _ (lc ℓ T y) odd).union (bad_finite E p)).toFinset
  covers _ h := (Set.Finite.mem_toFinset _).mpr h
  label _ := 1

theorem kept_iff (q : Nat.Primes) :
    q ∈ (assignment ℓ T y E odd).kept ↔ q ∈ active E p (baseline ℓ T y) ∨ bad E p q :=
  Set.Finite.mem_toFinset _

theorem fresh {q : Nat.Primes} (ht : q ∈ T) (good : ¬ bad E p q) :
    q ∉ (assignment ℓ T y E odd).kept := by
  rw [kept_iff]
  exact not_or.mpr ⟨fun h => unramified ℓ T y (fun e => good (.inl e)) ht h.2.1,good⟩

theorem away_band (J : Split.Band) (inside : J.primes ⊆ T)
    (good : ∀ q ∈ J.primes, ¬ bad E p q) :
    Disjoint J.primes (assignment ℓ T y E odd).kept :=
  Finset.disjoint_left.mpr fun q h => fresh ℓ T y E odd (inside h) (good q h)

def InvisibleOff (v : Fin m → Nat.Primes) : Prop :=
  ∀ q ∈ T, q ∉ Set.range v → q ≠ p → bad E p q ∨ 0 < width E p q →
    ℓ (PowerLocal.Split.value y.2 q) = 1

variable {v : Fin m → Nat.Primes}

theorem invisible_of_support
    (h : ∀ q ∈ PowerLocal.Split.support y.2 ∩ T, q ∉ Set.range v →
      ¬ bad E p q ∧ width E p q = 0) : InvisibleOff ℓ T y E v := by
  intro q ht hn _ test
  by_cases hs : q ∈ PowerLocal.Split.support y.2
  · have e := h q (Finset.mem_inter.mpr ⟨hs,ht⟩) hn
    exact (test.elim e.1 e.2.not_gt).elim
  · rw [PowerLocal.Split.value_off _ hs,map_one]

theorem elsewhere (h : InvisibleOff ℓ T y E v) (q : Nat.Primes) (hn : q ∉ Set.range v)
    (ne : q ≠ p) (test : bad E p q ∨ 0 < width E p q) :
    ℓ (PowerLocal.Split.value y.2 q) = Tame.read (baseline ℓ T y) q := by
  by_cases ht : q ∈ T
  · exact (h q ht hn ne test).trans (blank ℓ T y ne ht (Tame.lift_mem _)).symm
  · exact (original ℓ T y ne ht).symm

end Removed
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Removed.assignment
#print axioms ECPoints.PowerLocal.Replacement.Removed.away_band
#print axioms ECPoints.PowerLocal.Replacement.Removed.invisible_of_support
#print axioms ECPoints.PowerLocal.Replacement.Removed.elsewhere
