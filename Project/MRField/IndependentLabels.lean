import MRField.GraphCut
import MRField.Neutral
import MRField.StepCount

/-!
# Local conditions for independent labels at different marked places

A label gives the proposed twist on the decomposition subgroup. The
primitive is truncated uniformly. Restriction to a smaller coefficient
group is literally an inverse image.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l) {φ : GK k →* Indices p a} {hc : IsLocallyConstant φ}

abbrev Labels (k : Type) [Field k] (p a : ℕ) := Marked → GK k → Indices p a

abbrev atLabel (θ : Labels k p a) (v : Marked) := graph N (groupAt k v) (θ v)

variable (H : Block N) (θ : Labels k p a) (v : Marked)

def cut : AddSubgroup (groupAt k v → N.Space) :=
  boundaryCut N H (groupAt k v) (θ v)

def space := staged (neutral N).action H.H (Good A p) (cut N H θ)

theorem small_cut :
    Finite (cut N H θ v) ∧ Nat.card (cut N H θ v) ≤
      Nat.card (D A p a k).ker ^ (Coeff.e p a + 1) := by
  have hd := finite_delta A p a
  have hm := first_finite N
  have ht := LiftGap.finite_levels N.parameter (Coeff.e p a + 1)
  let S := level N.parameter (Coeff.e p a + 1)
  have ht' : Finite (S.map (atLabel N θ v)) := by
    have e := Isogeny.Kernel.card_image S (atLabel N θ v)
    apply Nat.finite_of_card_ne_zero
    apply right_ne_zero_of_mul (a := Nat.card ((atLabel N θ v).ker ⊓ S : AddSubgroup _))
    rw [e]
    exact Nat.card_pos.ne'
  have h : cut N H θ v ≤ S.map (atLabel N θ v) := inf_le_left
  refine ⟨sub_finite h,(sub_card h).trans ?_⟩
  have e : Nat.card S = Nat.card (D A p a k).ker ^ (Coeff.e p a + 1) :=
    ((neutral N).levels_card (delta_surj p a A) (LiftGap.finite_levels _ _) _).trans
      (level.size _ _ (delta_surj p a A))
  rw [← e]
  exact Nat.le_of_dvd Nat.card_pos ⟨_,(Isogeny.Kernel.card_image S
    (atLabel N θ v)).symm.trans (mul_comm _ _)⟩

theorem block_unramified : unramified (neutral N).action H.H (Good A p) :=
  fun v hv t ht x hx => neutral_unramified N v hv t ht x (H.killed hx)

theorem finite_space (s : Finset Marked) : Finite (space N H θ s) := by
  have := block_finite N H
  exact staged_finite (block_unramified N H) (good_primes A p)
    (fun w _ => (small_cut N H θ w).1)

theorem local_agrees (hc : IsLocallyConstant φ) (hv : suitable A φ v)
    (he : ∀ t ∈ groupAt k v, θ v t = φ t) :
    cut N H θ v = (specialize N φ hc).condition (useBlock N H φ hc)
      (groupAt k v) (Coeff.e p a) := by
  exact boundary_eq hc N H (groupAt k v) (θ v) he (on_inertia v.2 hv.1) hv.2 (contained v.2 k)

end MRField.Ambient
#print axioms MRField.Ambient.finite_space
#print axioms MRField.Ambient.local_agrees
