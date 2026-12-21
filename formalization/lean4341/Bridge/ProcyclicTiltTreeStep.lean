import Bridge.ProcyclicTiltTreeMix
import Bridge.ProcyclicTiltPrecision

/-!
# Only activity and joint vanishing need to be counted on a prefix
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree
open Filter Finset
open scoped Topology Classical


open ECPoints.Drift
variable {Ω : Type} {r : Ω → ℕ} {good : Ω → Prop}
    {t : List ℚ} {h : ℕ}

variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))

variable {C : Subgroup G} (hd : C ∈ Margin.active π)
local notation "μ₀" => probability p d π C

include hd in
theorem branch (hp : 3 ≤ p.val)
    (s : Finset Ω) (A U : Ω → Prop)
    (freq : |rate s A - (μ₀)| ≤ precision p d)
    (both : 2 ≤ h → rate s (fun x => A x ∧ U x) ≤
      (μ₀) / (p.val:ℚ)^2 + precision p d)
    (up : Exposure r good t (h+1) ((s.filter A).filter U))
    (dn : Exposure r good t (h-1) ((s.filter A).filter fun x => ¬U x))
    (stay : Exposure r good t h (s.filter fun x => ¬A x)) :
    Exposure r good (lower (μ₀) :: t) h s := by
  have hm : mass (s.filter A) + mass (s.filter fun x => ¬A x) = mass s := by
    rw [← mass_union _ _ (split s A),glue]
  have dis : Disjoint (((s.filter A).filter U).disjUnion
      ((s.filter A).filter fun x => ¬U x) (split (s.filter A) U))
      (s.filter fun x => ¬A x) := by rw [glue]; exact split _ _
  suffices Exposure r good (lower (μ₀) :: t) h
      ((((s.filter A).filter U).disjUnion
      ((s.filter A).filter fun x => ¬U x) (split (s.filter A) U)).disjUnion
      (s.filter fun x => ¬A x) dis) by simpa only [glue] using this
  refine expose p d π hd _ _ _ _ dis hp ?_ ?_ up dn stay
  · rwa [glue,share,hm]
  · intro hh
    rw [← mass_union _ _ (split (s.filter A) U),glue,hm]
    refine le_trans (Eq.le ?_) (both hh)
    unfold rate
    apply congrArg (fun V : Finset Ω => mass V / mass s)
    ext x
    simp only [mem_filter,and_assoc]

theorem rate_mono {s : Finset Ω} {a b : Ω → Prop}
    (le : ∀ x ∈ s, a x → b x) : rate s a ≤ rate s b := by
  refine div_le_div_of_nonneg_right ?_ (mass_nonneg s)
  exact Nat.cast_le.mpr (card_le_card (fun x hx =>
    let h := mem_filter.mp hx
    mem_filter.mpr ⟨h.1,le x h.1 h.2⟩))

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.branch
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.rate_mono
