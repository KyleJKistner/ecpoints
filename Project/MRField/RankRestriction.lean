import MRField.ResidualInto

/-! # Restriction to chosen labels and the loss of a bounded number of sites -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l)
variable (H : Block N) (θ η : Labels k p a) (s : Finset Marked) (v : Marked)

def same (s : Finset Marked) (θ η : Labels k p a) : Prop :=
  ∀ v ∈ s, ∀ g ∈ groupAt k v, θ v g = η v g

theorem same_cut (he : ∀ g ∈ groupAt k v, θ v g = η v g) :
    cut N H θ v = cut N H η v := by
  have h : atLabel N θ v = atLabel N η v := by
    apply AddMonoidHom.ext
    intro x
    funext g
    change N.action.boundary x (g.val,θ v g.val) =
      N.action.boundary x (g.val,η v g.val)
    rw [he _ g.prop]
  unfold cut boundaryCut
  rw [show graph N (groupAt k v) (θ v) = graph N (groupAt k v) (η v) from h]

theorem same_space (he : same s θ η) : space N H θ s = space N H η s := by
  apply AddSubgroup.ext
  intro z
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
  exact forall_congr' fun v => forall_congr' fun hv => by rw [same_cut N H θ η v (he v hv)]

theorem same_rank (he : same s θ η) : rnk N H θ s = rnk N H η s := by
  rw [rnk,rnk,same_space N H θ η s he]

theorem extra (t : Finset Marked) :
    rnk N H θ (s ∪ t) ≤ rnk N H θ s + stepSize A p a * t.card := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert w t hw ih =>
    rw [Finset.union_insert,Finset.card_insert_of_notMem hw,mul_add,mul_one,← add_assoc]
    exact (increase N H θ _ _).trans (Nat.add_le_add_right ih _)

end MRField.Ambient
#print axioms MRField.Ambient.same_space
#print axioms MRField.Ambient.extra
