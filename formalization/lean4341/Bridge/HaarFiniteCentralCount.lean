import Bridge.HaarFiniteLabelFrequency
import Bridge.PowerLocalApproxCountsLimit

/-!
# Concentration of prime counts in the central range

The result is simultaneous in the choice of a finite window and a set
of admissible labels at every prime. A main term for the deterministic
weighted prime sum supplies the corresponding empirical frequency.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200

namespace ECPoints.Conductor.HaarFinite.Tame
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Filter Topology Asymptotics
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G]
  (S : PrimeSet) (I : ℝ → PrimeSet) (A : ℝ → Nat.Primes → Finset G)

def scale (X : ℝ) : ℝ := Real.log (Real.log X)

theorem scale_top : Tendsto scale atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

def hit (X : ℝ) (q : Nat.Primes) (x : Sample G S X) : Prop := Split.value x q ∈ A X q

def expected (X : ℝ) (q : Nat.Primes) : ℝ := labelMass q (A X q)

def expectedCount (X : ℝ) := ApproxCounts.mass (I X) (expected A X)

def observedCount (X : ℝ) (x : Sample G S X) :=
  ApproxCounts.count (I X) (hit S A X) x

structure CentralFamily : Prop where
  window : ∀ᶠ X : ℝ in atTop, ∀ q ∈ I X, Central X q
  allowed : ∀ᶠ X : ℝ in atTop, ∀ q ∈ I X, A X q ⊆ labels G S q

variable {S I A} [Nontrivial G] (C : CentralFamily S I A)

include C

theorem CentralFamily.singles (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X in atTop, ApproxCounts.Singles (I X) (hit S A X) (expected A X) ε := by
  filter_upwards [C.window,C.allowed,label_central G S he] with X hX hA h
  exact fun q hq => h q (hX q hq) _ (hA q hq)

theorem CentralFamily.pairs (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X in atTop, ApproxCounts.Pairs (I X) (hit S A X) (expected A X) ε := by
  filter_upwards [C.window,C.allowed,label_pair_central G S he] with X hX hA h
  exact fun q hq r hr hne => h q r hne (hX q hq) (hX r hr) _ (hA q hq) _ (hA r hr)

theorem CentralFamily.concentration (hb : expectedCount I A =O[atTop] scale)
    {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun X => prob (fun x : Sample G S X =>
      δ * scale X ≤ |observedCount S I A X x - expectedCount I A X|)) atTop (𝓝 0) :=
  ApproxCounts.tendsto_tail I (hit S A) (expected A) scale scale_top
    (Eventually.of_forall fun _ q _ => mass_nonneg q _) hb C.singles C.pairs hd

theorem CentralFamily.frequency {γ : ℝ}
    (hm : Tendsto (fun X => expectedCount I A X / scale X) atTop (𝓝 γ))
    {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun X => prob (fun x : Sample G S X =>
      δ ≤ |observedCount S I A X x / scale X - γ|)) atTop (𝓝 0) :=
  ApproxCounts.tendsto_ratio I (hit S A) (expected A) scale scale_top
    (Eventually.of_forall fun _ q _ => mass_nonneg q _) hm C.singles C.pairs hd

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.CentralFamily.concentration
#print axioms ECPoints.Conductor.HaarFinite.Tame.CentralFamily.frequency
