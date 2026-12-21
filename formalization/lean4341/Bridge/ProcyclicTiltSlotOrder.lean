import Bridge.ProcyclicTiltPrimeGood

/-!
# An ordered list of slots has unique cardinality and unique placement
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000


variable {A : Type} [LinearOrder A] (s : Finset A) (w : A → ℕ)

def atSet {m : ℕ} (v : Fin m → A) (distinct : Function.Injective v)
    (full : Set.range v = (↑s : Set A)) : Fin m ≃ ↥s :=
  Equiv.ofBijective (fun i => ⟨v i, mem_coe.mp (full ▸ Set.mem_range_self i)⟩)
    ⟨fun _ _ h => distinct (congrArg Subtype.val h),by
      intro q
      have h : q.val ∈ Set.range v := by rw [full]; exact q.property
      obtain ⟨i,hi⟩ := h
      exact ⟨i,Subtype.ext hi⟩⟩

omit [LinearOrder A] in
theorem card_eq {m : ℕ} (v : Fin m → A) (distinct : Function.Injective v)
    (full : Set.range v = (↑s : Set A)) : m = s.card := by
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_congr (atSet s v distinct full)

theorem canonical (v : Fin s.card → A) (distinct : Function.Injective v)
    (full : Set.range v = (↑s : Set A)) (decr : Antitone (fun i => w (v i)))
    (tie : ∀ i j, i < j → w (v i) = w (v j) → v i < v j) :
    v = enumerate s w := by
  let e := s.orderIsoOfFin rfl
  let σ := (atSet s v distinct full).trans e.symm.toEquiv
  have he (i : Fin s.card) : s.orderEmbOfFin rfl (σ i) = v i :=
    congrArg Subtype.val (e.apply_symm_apply (atSet s v distinct full i))
  have eq : σ = Tuple.sort (sortWeight s w) := by
    apply Tuple.eq_sort_iff.mpr
    constructor
    · intro i j h
      change w (s.orderEmbOfFin rfl (σ j)) ≤ w (s.orderEmbOfFin rfl (σ i))
      rw [he,he]
      exact decr h
    · intro i j h hw
      change w (s.orderEmbOfFin rfl (σ i)) = w (s.orderEmbOfFin rfl (σ j)) at hw
      rw [he,he] at hw
      apply (s.orderEmbOfFin rfl).lt_iff_lt.mp
      rw [he,he]
      exact tie i j h hw
  funext i
  rw [enumerate,← eq,he]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.atSet
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.card_eq
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.canonical
