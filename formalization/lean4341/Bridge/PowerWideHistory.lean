import Bridge.PowerWideCell

/-!
# One residual class at a time on the absolute Selmer space

The old space is constant on the cell. The new prime, the global
character and the set of future positions may all vary. This permits
arbitrary choices of effective graph labels once the old space is fixed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 8900
set_option synthInstance.maxHeartbeats 300000
namespace ECPoints.PowerLocal
open Module OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Global.NorthBridge MarkedData
open scoped Classical ECPoints.Tate

variable {Ω : Type*} (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (d : ℕ) (odd : 3 ≤ p.val) (s : Finset Ω) (μ : Ω → ℚ)
  (old new : Ω → ℕ) (before after : Ω → Prop)

local notation "V" => Curve.residualH1 E p
local notation "C" => Multiplicative (ZMod (p.val^(d+1)))
local notation "k" => ZMod p

structure WideCell where
  prior : Submodule (k) (V)
  place : Ω → Nat.Primes
  character : Ω → GQ →* (C)
  later : Ω → Set Nat.Primes
  lc : ∀ ω ∈ s, IsLocallyConstant (character ω)
  scheduled : ∀ ω ∈ s, p ∉ later ω ∧ place ω ∉ later ω
  effective : ∀ ω ∈ s, place ω ∈ retainedEffective E p d (character ω)
  width_two : ∀ ω ∈ s, width E p (place ω) = 2
  previous : ∀ ω ∈ s, prior = stage E p d (character ω) (insert (place ω) (later ω))
  past : ∀ ω ∈ s, before ω ∧ old ω = finrank (k) prior
  change : ∀ ω ∈ s, after ω → new ω = finrank (k) (stage E p d (character ω) (later ω))
  single : SingleAt (W := fun ω => Curve.classesAt E p (place ω)) s μ prior (fun ω => Curve.restrictAt E p (place ω))

variable {E p d s μ old new before after}
  (c : WideCell E p d s μ old new before after)

namespace WideCell

include odd c in
theorem dominated : OneClass.Dominated (ZMod p) μ s old new before after := by
  by_cases hn : s.Nonempty
  · obtain ⟨u,hu⟩ := hn
    have : FiniteDimensional (k) c.prior := by
      rw [c.previous u hu]
      let := stage_finite E p d (c.character u) (c.lc u hu) odd (insert (c.place u) (c.later u))
      infer_instance
    let : ∀ ω, FiniteDimensional (k) (Curve.classesAt E p (c.place ω)) :=
      fun ω => by
        let := Curve.finite_at E p (c.place ω)
        infer_instance
    refine @dominates Ω (k) (V) _ _ _ _ (fun ω => Curve.classesAt E p (c.place ω))
      _ _ s μ c.prior (fun ω => Curve.restrictAt E p (c.place ω)) _ _
      (fun ω => Curve.unramifiedAt E p (c.place ω)) ?_ ?_ ?_ old new before after ?_ ?_
    · intro ω hω
      have h := (c.effective ω hω).1.1
      exact (Curve.unramified_good_frob E p (c.place ω)
        (fun e => h (.inl e)) (by_contra fun n => h (.inr n))).trans (c.width_two ω hω)
    · intro ω hω
      rw [c.previous ω hω,old_image]
      exact inf_le_right
    · exact c.single
    · exact c.past
    · intro ω hω ha
      have h := width_balance E p (c.place ω) d (c.character ω) (c.lc ω hω) odd
        (c.later ω) (c.scheduled ω hω).1 (c.scheduled ω hω).2 (c.effective ω hω)
      rw [c.width_two ω hω] at h
      rw [c.change ω hω ha,c.previous ω hω]
      exact h
  · exact .inl (fun ω hω => (hn ⟨ω,hω⟩).elim)

end WideCell
end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.WideCell.dominated
