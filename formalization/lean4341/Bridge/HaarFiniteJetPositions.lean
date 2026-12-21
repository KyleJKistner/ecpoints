import Bridge.HaarFiniteJetColumn
import Bridge.HaarFiniteTrialSlots

/-!
# Reading selected positions in chronological order

Each array position gets a block of trials in row-major order.
The first successful trial from each block preserves this order.
A nonzero one-pair prescription is needed only for the last row.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite

open Selmer Selmer.Difference Selmer.SwitchRing
open scoped Classical

variable {p : Nat.Primes} {j l r m d : ℕ} {Ω J : Type*}

def trialOrder (q : Fin j × Fin l) : ℕ := (finProdFinEquiv q).val

theorem trialOrder_injective :
    Function.Injective (trialOrder : Fin j × Fin l → ℕ) := by
  intro a b h
  exact finProdFinEquiv.injective (Fin.ext h)

theorem chosenSlots_strict (hj : j < m) (P : Trials.Search Ω J)
    {x : Ω} (hx : P.found (j * l) r x) {a b : Fin j × Fin l}
    (hab : trialOrder a < trialOrder b) :
    (chosenSlots hj P hx a).val < (chosenSlots hj P hx b).val := by
  have step := Nat.mul_le_mul_left r hab
  change r * (trialOrder a + 1) ≤ r * trialOrder b at step
  rw [Nat.mul_add, Nat.mul_one] at step
  change (firstTrials P hx (finProdFinEquiv a)).val + r * trialOrder a <
    (firstTrials P hx (finProdFinEquiv b)).val + r * trialOrder b
  have h := (firstTrials P hx (finProdFinEquiv a)).isLt
  omega

theorem earlier_chosenSlots (hj : j < m) (P : Trials.Search Ω J)
    {x : Ω} (hx : P.found (j * l) r x) (q : Fin j × Fin l) :
    earlier (fun a => (chosenSlots hj P hx a).val) q = earlier trialOrder q := by
  ext a
  simp only [earlier, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ha => ?_, chosenSlots_strict hj P hx⟩
  rcases lt_trichotomy (trialOrder a) (trialOrder q) with h|h|h
  · exact h
  · exact (lt_irrefl _ ((trialOrder_injective h) ▸ ha)).elim
  · exact (not_lt_of_ge (chosenSlots_strict hj P hx h).le ha).elim

theorem trialOrder_sameColumn (a b : Fin j) (h : Fin l) :
    trialOrder (a, h) < trialOrder (b, h) ↔ a.val < b.val := by
  change h.val + l * a.val < h.val + l * b.val ↔ _
  rw [Nat.add_lt_add_iff_left, Nat.mul_lt_mul_left (Nat.zero_lt_of_lt h.isLt)]

theorem oldColumn_earlier_iff (q : Fin j × Fin l) :
    oldColumn q ⊆ earlier trialOrder q ↔ q.1.val + 1 = j := by
  rcases q with ⟨a, h⟩
  constructor
  · intro hs
    change a.val + 1 = j
    by_contra hne
    let b : Fin j := ⟨a.val + 1, by omega⟩
    have hm : (b, h) ∈ oldColumn (a, h) := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
      intro he
      have hb : a.val + 1 = a.val := congrArg (fun c : Fin j × Fin l => c.1.val) he
      omega
    have ht := (trialOrder_sameColumn b a h).mp (Finset.mem_filter.mp (hs hm)).2
    change a.val + 1 < a.val at ht
    omega
  · intro ha q hq
    change a.val + 1 = j at ha
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hq
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (trialOrder_sameColumn b a h).mpr ?_⟩
    have hne' : b.val ≠ a.val := fun he => hne (Prod.ext (Fin.ext he) rfl)
    omega

theorem jetTarget_trialOrder (q : Fin j × Fin l) (V : ResidualMatrix p d) :
    jetTarget (earlier trialOrder q) q V =
      if q.1.val + 1 = j then oldProduct p q • V.map (algebraMap (ZMod p.val) (PrefixRing p j l))
        else 0 := by
  rw [jetTarget_eq _ q (earlier_fresh trialOrder q)]
  simp only [oldColumn_earlier_iff]

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.earlier_chosenSlots
#print axioms ECPoints.Conductor.HaarFinite.jetTarget_trialOrder
