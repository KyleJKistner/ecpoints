import MRField.Adjacent

/-!
# Counting the local conditions on every stable residual subspace

The count is on cocycles. Dividing it by the full size of H accounts
for both the coboundaries and the term h⁰(H).
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace MRField.Isogeny.Kernel
open MRField
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  {ρ : DiscreteAction G M} {D : AddMonoid.End M} {l b : ℕ}
  (N : Kernel ρ D l) (H : N.Subspace) (U : Set G)

def lifts (b : ℕ) := ((N.extend H).invariants U b).comap (N.project H)
def condition (b : ℕ) := (N.lifts H U b).map (N.coboundary U)

theorem lifts_iff (x : N.Space) :
    x ∈ N.lifts H U b ↔ (∀ g ∈ U, N.action.boundary x g ∈ H.H) ∧
      (N.parameter^b) x ∈ H.H := by
  have e (t : U) : (N.extend H).coboundary U (N.project H x) t =
      N.project H (N.action.boundary x t.val) := by
    change (N.extend H).action.act t.val (N.project H x) - _ = _
    rw [project_action,DiscreteAction.boundary,map_sub]
  change (_ ∈ ((N.extend H).coboundary U).ker ∧ N.project H x ∈ level _ b) ↔ _
  rw [project_iff,AddMonoidHom.mem_ker,funext_iff]
  apply and_congr_left'
  simp only [e,Pi.zero_apply,← AddMonoidHom.mem_ker,N.project_ker,Subtype.forall]

def Enough (N : Kernel ρ D l) (U : Set G) (b : ℕ) : Prop :=
  ∀ x ∈ level N.parameter (b+1), (∀ g ∈ U, N.action.act g x = x) → x ∈ level N.parameter b

theorem intersection (h : N.Enough U b) :
    (N.coboundary U).ker ⊓ N.lifts H U b = N.invariants U b := by
  ext x
  change (_ ∧ x ∈ N.lifts H U b) ↔ _ ∧ x ∈ level N.parameter b
  rw [lifts_iff]
  apply and_congr_right
  intro e
  have zero (g : G) (hg : g ∈ U) : N.action.boundary x g = 0 :=
    congrFun (show N.coboundary U x = 0 from e) ⟨g,hg⟩
  refine ⟨fun k => h x ?_ (fun g hg => sub_eq_zero.mp (zero g hg)),fun k => ?_⟩
  · rw [level.mem,pow_succ',end_mul]
    exact H.killed k.2
  exact ⟨fun g hg => by rw [zero g hg]; exact H.H.zero_mem, by
    rw [(level.mem _ _).mp k]
    exact H.H.zero_mem⟩

theorem card_image {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (S : AddSubgroup A) (f : A →+ B) :
    Nat.card (f.ker ⊓ S : AddSubgroup A) * Nat.card (S.map f) = Nat.card S := by
  rw [← AddSubgroup.relIndex_bot_left,← AddSubgroup.relIndex_ker,
    AddSubgroup.relIndex_inf_mul_relIndex,bot_inf_eq,AddSubgroup.relIndex_bot_left]

theorem condition_size (h : N.Enough U b) :
    counts N b U * Nat.card (N.condition H U b) =
      Nat.card H.H * counts (N.extend H) b U := by
  have e := card_image (N.lifts H U b) (N.coboundary U)
  rw [intersection _ _ _ h,invariant_card] at e
  apply e.trans
  have t := card_image (N.lifts H U b) (N.project H)
  have sub : (N.project H).ker ≤ N.lifts H U b := (N.project H).ker_le_comap _
  rw [inf_eq_left.mpr sub,N.project_ker,lifts,
    AddSubgroup.map_comap_eq_self_of_surjective (N.project_surj H),invariant_card] at t
  exact t.symm

end MRField.Isogeny.Kernel
#print axioms MRField.Isogeny.Kernel.condition_size
