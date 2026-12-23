import MRField.Residual

/-!
# Finding the last nontrivial rotation in ramified inertia
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
namespace MRField.Orbit
open MRField
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {p a l n : ℕ} [hp : Fact p.Prime]
    {φ : G →* Indices p a} {hc : IsLocallyConstant φ}
    {I : Subgroup G}

theorem inertia_last (h : ¬ I ≤ φ.ker) :
    ∃ t ∈ I, orderOf (φ t) = p := by
  obtain ⟨u,hu,hne⟩ := Set.not_subset.mp h
  have hd : orderOf (φ u) ∣ p^(a+1) := by
    have card : Nat.card (Indices p a) = p^(a+1) := HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _
    exact (orderOf_dvd_natCard (φ u)).trans (dvd_of_eq card)
  obtain ⟨j,_,he⟩ := (Nat.dvd_prime_pow hp.out).mp hd
  cases j with
  | zero =>
    rw [pow_zero,orderOf_eq_one_iff] at he
    exact (hne he).elim
  | succ j =>
    have div : p^j ∣ orderOf (φ u) := by rw [he,pow_succ]; exact dvd_mul_right _ _
    refine ⟨u^(p^j),I.pow_mem hu _,?_⟩
    rw [map_pow,orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero) div,he,
      pow_succ,Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]

theorem last_of_order {t : Indices p a} (ht : orderOf t = p) :
    LastStep p a = Subgroup.zpowers t := by
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · apply Subgroup.zpowers_le.mpr
    change t^p = 1
    exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ht)
  rw [last_group,Nat.card_zpowers,order_last,Nat.card_zpowers,ht]

theorem sum_rot {t : Indices p a} (ht : orderOf t = p) (x : Points p a M) :
    ∑ i ∈ Finset.range p, shift (LastStep p a) M (t^i) x = 0 := by
  apply Subtype.ext
  funext j
  let ev : Points p a M →+ M := ⟨⟨fun y => y.val j,rfl⟩,fun _ _ => rfl⟩
  change ev (∑ i ∈ Finset.range p, shift (LastStep p a) M (t^i) x) = 0
  have e := (mem.mp x.prop) j
  rw [trace_gen _ (last_of_order ht),ht] at e
  rw [map_sum]
  exact e

end MRField.Orbit
#print axioms MRField.Orbit.inertia_last
#print axioms MRField.Orbit.sum_rot
