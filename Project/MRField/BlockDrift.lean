import MRField.DriftStep
import MRField.SpecialCover

/-! # One-step local estimates for residual ranks -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l)
variable (H : Block N) (θ : Labels k p a) (s : Finset Marked) (v : Marked)

theorem size_block : Nat.card H.H = p ^ Nat.log p (Nat.card H.H) := by
  have := block_finite N H
  exact Kernel.size_via (fun x : H.H => Subtype.ext ((neutral N).killed_first (H.killed x.prop)))

theorem size_cut : Nat.card (cut N H θ v) = p ^ Nat.log p (Nat.card (cut N H θ v)) := by
  have := (small_cut N H θ v).1
  exact Kernel.size_via (fun x : cut N H θ v => Subtype.ext (funext fun g =>
    (neutral N).killed_first (H.killed (x.prop.2 g))))

def misses :=
  ¬ cut N H θ v ≤ seen k v (space N H θ (insert v s))

theorem card_decreases {X : Type} [AddCommGroup X] {U V : AddSubgroup X}
    (hf : Finite V) (hle : U ≤ V) (hne : ¬ V ≤ U) : Nat.card U < Nat.card V :=
  AddSubgroup.card_lt_of_lt (lt_of_le_not_ge hle hne)

theorem drift (e : Bool)
    (ho : Nat.card H.H ≤ Nat.card (seen k v (space N H θ s)))
    (hn : e = true → misses N H θ s v) :
    (rnk N H θ (insert v s) : ℤ) ≤ rnk N H θ s + gain N H θ v - (if e then 1 else 0) := by
  have hfin : Finite (cut N H θ v) := (small_cut N H θ v).1
  have hs : seen k v (space N H θ (insert v s)) ≤ cut N H θ v :=
    at_site (Finset.mem_insert_self _ _)
  have he : Nat.card (space N H θ (insert v s)) * Nat.card (seen k v (space N H θ s)) =
      Nat.card (space N H θ s) * Nat.card (seen k v (space N H θ (insert v s))) :=
    @counts_step k N.Space _ _ _ (neutral N).action H.H (Good A p) (cut N H θ) s v
      (block_unramified N H)
  rw [rank_power,rank_power] at he
  exact rank_drift hp.out (size_block N H) (size_cut N H θ v) he ho
    (@sub_card _ _ _ _ hfin hs) e (fun h => card_decreases hfin hs (hn h))

end MRField.Ambient
#print axioms MRField.Ambient.drift
