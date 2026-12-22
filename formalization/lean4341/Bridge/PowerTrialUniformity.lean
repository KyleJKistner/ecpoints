import Bridge.PowerTrialAveraged

/-!
# The exceptional loss tends to zero at every fixed trial multiplicity
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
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

open PairSchedule PairSchedule.Adaptive ECPoints.PowerLocal.Replacement
open ECPoints.Global.RelativeVariety.Residues
open scoped ECPoints.Tate
variable {m l r : ℕ}

open ECPoints.Curve ECPoints.Global.RelativeVariety
open Selmer
open scoped Fin.CommRing
set_option synthInstance.maxHeartbeats 420000


variable [Nontrivial G] (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (hp : 3 ≤ p.val) (hi : (ECPoints.Curve.residual E p).IsIrreducible) (hG : IsPGroup p.val G)
    (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val^(k+1))))
    (T : PrimeSet) (bad : ∀ v, IsBadPrime E p v → v ∈ ({p} ∪ T : PrimeSet))
    {C : Subgroup G} (hC : C ∈ cyclicSubgroups G) (full : C.map ℓ = ⊤)
    (d m l M r : ℕ)
    (hr : 0 < r) (dim : ∀ w : Target d m, recordCap p w.order l d ≤ M)
    (pos : 0 < M)
    {D g : ℕ} (size : Nat.card G ≤ p.val ^ g) (cap : fieldCap p g M ≤ D)
    (W : IdealLaw D)

include hi hG bad hC full hr dim pos size cap W in
theorem eventually_prepared :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ X : ℝ in atTop, PreparedAt E p hp k ℓ d m l M r X (e X) := by
  let S : PrimeSet := {p} ∪ T
  have hD := (fieldCap_ge p g M).trans cap
  obtain ⟨err,he,hX⟩ := ideal_prefixes p hp hG W S hD
  have hn := Packet.ideal_ready W S hD g M S.card E p
  let loss := fun Y : ℝ => prob (fun a : ↥(MarkedSpace G Y) =>
    ¬ supplied E p k ℓ T hp hG C m l r a)
  have hb : Tendsto loss atTop (𝓝 0) := band_rare E p k ℓ T hp hG hC hi ((m-1)*l*r)
  refine ⟨fun Y => loss Y + err Y,by simpa only [zero_add] using hb.add he,?_⟩
  filter_upwards [hX,hn] with X hx norm
  let : Fintype ↥(MarkedSpace G X) :=
    (markedSpace_finite (Tame.marked_sieve G p hp hG).kw X).fintype
  exact averaged E p k ℓ (fun _ => True) T hp hG C hi d m l r W hD bad full hr
    (fun _ => trivial) size cap dim pos norm (hx (record E p k ℓ (fun _ => True) T hp hG))

include hi hG in
/-- The grid fixes the caps before any marked sample is inspected. -/
theorem prepared (primes : ∀ D : ℕ, 2 ≤ D → Nonempty (IdealLaw D)) :
    PreparedEstimates E p hp G := by
  intro k ℓ sur d m _
  have hs : {v : Nat.Primes | ¬ Ramification.Good E v}.Finite :=
    eventually_cofinite.mp (ECPoints.Curve.good_cofinite E)
  let T := hs.toFinset
  have bad : ∀ v, IsBadPrime E p v → v ∈ ({p} ∪ T : PrimeSet) := by
    rintro v (rfl|h)
    · simp
    exact Finset.mem_union.mpr (.inr (hs.mem_toFinset.mpr h))
  obtain ⟨C,hC,full,_⟩ := band_supply E p k ℓ T hp hG hi sur
  apply PreparedEstimate.of_tendsto
  intro l _
  let M := targetCap p d m l
  let g := Nat.card G
  have pos : 0 < M := targetCap_pos p d m l
  obtain ⟨W⟩ := primes _ (fieldCap_ge p g M)
  exact ⟨M,pos,fun r hr => eventually_prepared E p hp hi hG k ℓ T bad hC full d m l M r
    hr (le_targetCap p d m l) pos (small_group p G hp) le_rfl W⟩

end Sites
end ECPoints.Exclusion.Pair

#print axioms ECPoints.Exclusion.Pair.Sites.eventually_prepared
#print axioms ECPoints.Exclusion.Pair.Sites.prepared
