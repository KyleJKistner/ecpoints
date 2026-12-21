import Bridge.PowerLocalBoxEquiv
import Bridge.PowerLocalConditioning

/-!
# Conditional product law for the occupied positions

An arbitrary coordinate restriction on primes and labels simply filters
the corresponding finite set of pairs. Both the original and restricted
uniform laws factor exactly, including when a set of choices is empty.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ECPoints.PowerLocal.Box.Data
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame Conditioning
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y : ℝ}
  {ι : Type} [Fintype ι] (D : Data G S Y ι) (P : ι → Nat.Primes → G → Prop)

/-- A rectangular event stated directly on the original conductor tuple. -/
def Test (x : Sample G S Y) : Prop :=
  ∀ i q, q ∈ Split.support x → D.region i q → P i q (Split.value x q)

theorem test_build (c : D.Config) :
    D.Test P (D.build c) ↔ ∀ i, P i (D.pick c i) (D.mark c i) := by
  constructor
  · intro h i
    rw [← D.value_pick]
    exact h i _ (by rw [D.support_build]; exact D.pick_mem c i) (D.pick_region c i)
  · intro h i q hq hr
    rw [← (D.mem_region_build c hr).mp hq, D.value_pick]
    exact h i

theorem test_read (x : D.Fiber) :
    D.Test P x.val ↔ ∀ i, P i (D.read x i).val.1 (D.read x i).val.2 := by
  have h := D.test_build P (D.read x)
  rw [D.build_read] at h
  exact h

/-- The reduced data obtained by further conditioning each position. -/
def restrict : Data G S Y ι where
  region := D.region
  unique := D.unique
  U := D.U
  v := D.v
  outside := D.outside
  valid := D.valid
  pairs i := (D.pairs i).filter (fun z => P i z.1 z.2)
  allowed i z h := D.allowed i z (Finset.mem_filter.mp h).1
  b := D.b
  upper i z h := D.upper i z (Finset.mem_filter.mp h).1
  budget := D.budget

theorem fits_restrict (x : Sample G S Y) :
    (D.restrict P).Fits x ↔ D.Fits x ∧ D.Test P x := by
  constructor
  · intro h
    exact ⟨⟨h.fixed, h.covered, h.occupied, fun i q hq hr =>
      (Finset.mem_filter.mp (h.eligible i q hq hr)).1⟩,
      fun i q hq hr => (Finset.mem_filter.mp (h.eligible i q hq hr)).2⟩
  · rintro ⟨h, ht⟩
    exact ⟨h.fixed, h.covered, h.occupied, fun i q hq hr =>
      Finset.mem_filter.mpr ⟨h.eligible i q hq hr, ht i q hq hr⟩⟩

def restrictedEquiv :
    (D.restrict P).Config ≃ {x : Sample G S Y // D.Fits x ∧ D.Test P x} :=
  (D.restrict P).equiv.trans (Equiv.subtypeEquivRight (D.fits_restrict P))

theorem config_rectangle :
    prob (fun c : D.Config => ∀ i, P i (D.pick c i) (D.mark c i)) =
      ∏ i, prob (fun z : ↥(D.pairs i) => P i z.val.1 z.val.2) := by
  let e := Equiv.subtypePiEquivPi
    (β := fun i => ↥(D.pairs i)) (p := fun i z => P i z.val.1 z.val.2)
  unfold prob Config pick mark
  rw [Nat.card_congr e, Nat.card_pi, Nat.card_pi, Nat.cast_prod, Nat.cast_prod,
    Finset.prod_div_distrib]

/-- Uniform on samples satisfying the box conditions means independent
uniform pairs at all occupied positions. -/
theorem rectangle :
    prob (fun x : D.Fiber => D.Test P x.val) =
      ∏ i, prob (fun z : ↥(D.pairs i) => P i z.val.1 z.val.2) := by
  rw [← prob_equiv D.equiv]
  simp only [D.equiv_val, D.test_build]
  exact D.config_rectangle P

/-- Apply a further rectangular event after restricting arbitrary positions.
A prescribed pair at any chosen position is one possible restriction. -/
theorem rectangle_restrict (Q : ι → Nat.Primes → G → Prop) :
    prob (fun x : {x : Sample G S Y // D.Fits x ∧ D.Test P x} => D.Test Q x.val) =
      ∏ i, prob (fun z : ↥((D.pairs i).filter fun t => P i t.1 t.2) =>
        Q i z.val.1 z.val.2) := by
  rw [← prob_equiv (Equiv.subtypeEquivRight (D.fits_restrict P))]
  exact (D.restrict P).rectangle Q

theorem prob_fits :
    prob D.Fits = (∏ i, ((D.pairs i).card : ℝ)) / Nat.card (Sample G S Y) := by
  rw [prob, D.card_fiber, Nat.cast_prod]

theorem prob_fits_test :
    prob (fun x : Sample G S Y => D.Fits x ∧ D.Test P x) =
      (∏ i, (((D.pairs i).filter (fun z => P i z.1 z.2)).card : ℝ)) /
        Nat.card (Sample G S Y) := by
  simp only [← D.fits_restrict]
  exact (D.restrict P).prob_fits

end ECPoints.PowerLocal.Box.Data
