import Bridge.PowerLocalSplit
import Bridge.PowerLocalMixture

/-!
# Transferring vanishing probabilities past a fixed set of primes

The exclusion set can be enlarged in an input estimate. The event is then
tested on the residual tuple after deleting the recorded coordinates.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
namespace ECPoints.PowerLocal.Split
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open Filter Topology

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet}

theorem full_of_keep (T : PrimeSet) {X : ℝ} (x : Sample G S X)
    (h : Full (keep T x)) : Full x := by
  intro g hg hm
  apply h g hg
  intro r hr
  have hf : (prime r).val ∈ (equiv G S T X x).2.1.val.primeFactors := r.property
  obtain ⟨hs, ht⟩ := (equiv_mem_factors T x (prime r)).mp hf
  let q : ↥x.1.val.primeFactors := ⟨r.val, hs⟩
  have he : ((keep T x).2 r).val = (x.2 q).val := equiv_label T x q ht
  exact hm q (he ▸ hr)

/-- This applies in particular to failure of fullness on the residual tuple. -/
theorem tendsto_keep (S T : PrimeSet)
    (P : ∀ X, Sample G (S ∪ T) X → Prop)
    (h : Tendsto (fun X => Conditioning.prob (P X)) atTop (𝓝 0)) :
    Tendsto (fun X => Conditioning.prob (fun x : Sample G S X =>
      P (X / cost (record T x)) (keep T x))) atTop (𝓝 0) := by
  have hh := Mixture.tendsto_prob_rescaled (T := Sample G (S ∪ T))
    (fun b : BadChoices G S T => cost b) cost_pos P h
  apply hh.congr'
  exact Eventually.of_forall fun X => (Conditioning.prob_equiv (equiv G S T X)
    (fun a => P (X / cost a.1) a.2)).symm

end ECPoints.PowerLocal.Split
