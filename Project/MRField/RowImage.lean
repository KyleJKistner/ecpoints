import MRField.RowField

/-! # Size, continuity and ramification of the selected image -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace MRField.Detection
open MRChecks MRChecks.ScalarRows MRChecks.EvaluationLists Module LinearMap
open scoped Classical
variable {G D I : Type} [Group G] [Group D] {p d : ℕ} [hp : Fact p.Prime]
    {φ : G →* D} {S Y : Space p φ}
variable (S Y : Space p φ) {J : Type} (x : I → S.E) (y : J → Y.E)

def pick : recordGroup S Y x y → G := Function.surjInv (QuotientGroup.mk'_surjective _)

theorem picked (t : recordGroup S Y x y) :
    recordMap S Y x y (pick S Y x y t) = t := Function.surjInv_eq _ t

theorem inject_record : Function.Injective (record S Y x y ∘ pick S Y x y) := by
  intro g t e
  have h := (record_iff S Y x y _ _).mpr e
  rwa [picked,picked] at h

theorem silent {g : G} (hg : g ∈ φ.ker)
    (h : ∀ i, S.x g (x i) = 0) (h' : ∀ i, Y.x g (y i) = 0) :
    recordMap S Y x y g = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨hg,h,h'⟩

variable [Finite I] [Finite J]

instance finite_record [Finite D] [Finite S.H] [Finite Y.H] : Finite (recordGroup S Y x y) :=
  Finite.of_injective _ (inject_record S Y x y)

theorem record_bound [Finite D] [Finite S.H] [Finite Y.H] :
    Nat.card (recordGroup S Y x y) ≤ Nat.card D *
      (Nat.card S.H ^ Nat.card I * Nat.card Y.H ^ Nat.card J) := by
  have h := Nat.card_le_card_of_injective _ (inject_record S Y x y)
  rwa [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_fun] at h

open Filter

theorem record_lc [TopologicalSpace G] (hc : IsLocallyConstant φ)
    (h : ∀ i, IsLocallyConstant (fun g => S.x g (x i)))
    (h' : ∀ i, IsLocallyConstant (fun g => Y.x g (y i))) :
    IsLocallyConstant (recordMap S Y x y) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hc g,
    eventually_all.mpr (fun i => (IsLocallyConstant.iff_eventually_eq _).mp (h i) g),
    eventually_all.mpr (fun i => (IsLocallyConstant.iff_eventually_eq _).mp (h' i) g)]
    with t ht ht' ht''
  exact (record_iff S Y x y _ _).mpr (Prod.ext ht (Prod.ext (funext ht') (funext ht'')))

end MRField.Detection
#print axioms MRField.Detection.record_bound
#print axioms MRField.Detection.record_lc
