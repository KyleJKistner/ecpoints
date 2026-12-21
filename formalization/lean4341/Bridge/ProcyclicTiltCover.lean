import Bridge.ProcyclicTiltActual

/-!
# Finite exceptional sets in the exterior rank charge

At good sites left out of the resampling vector, pay their actual widths.
In particular any fixed finite exceptional set contributes at most twice its size.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ)
    (π : G →* Sampling.Cyclic p (d+1))

local notation "M" => Sampling.Cyclic p (d+1)


open ECPoints.Global.NorthBridge OAI.NumberTheory.RankCircuits.XL North Selmer Module
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (φ : North.GQ →* G)
    (lc : IsLocallyConstant (π.comp φ)) (odd : 3 ≤ p.val)
    (S : Finset Nat.Primes) (T : Set Nat.Primes) (I : Finset Nat.Primes)
    (hi : ∀ v ∈ I, v ∈ MarkedData.active E p (π.comp φ))
    (cover : ∀ v ∈ MarkedData.active E p (π.comp φ), v ∉ T → v ∉ S → v ∈ I)
    (C : I → Subgroup G) (hc : ∀ v, C v ∈ Margin.active π)
    (types : ∀ v : I, (North.inertia v.val).map (φ.comp (North.loc v.val)) = C v)

omit [Fintype G] in
include lc odd in
theorem finite_cover (U : Finset Nat.Primes)
    (sub : ∀ v ∈ retainedEffective E p d (π.comp φ), v ∉ T → v ∉ S → v ∈ U) :
    finrank (ZMod p) (stage E p d (π.comp φ) T) ≤
      c₃ E p + S.card * 2 + ∑ v ∈ U, MarkedData.width E p v := by
  let F : (retainedEffective E p d (π.comp φ) \ T).Finite :=
    (effective_finite E p d (π.comp φ) lc odd).sdiff
  have hsub : F.toFinset ⊆ S ∪ U := by
    intro v hv
    obtain ⟨h,h'⟩ := F.mem_toFinset.mp hv
    exact mem_union.mpr (or_iff_not_imp_left.mpr (sub v h h'))
  have hs : ∑ v ∈ S, MarkedData.width E p v ≤ S.card * 2 := by
    simpa only [smul_eq_mul] using
      (sum_le_card_nsmul S (MarkedData.width E p) 2 (fun v _ => width_le_two E p v))
  have hu : ∑ v ∈ F.toFinset, MarkedData.width E p v ≤
      (∑ v ∈ S, MarkedData.width E p v) + ∑ v ∈ U, MarkedData.width E p v := by
    rw [← sum_union_inter]
    exact (sum_le_sum_of_subset hsub).trans (Nat.le_add_right _ _)
  apply (initial_cost E p d _ lc odd T _ (fun _ => F.mem_toFinset)).trans
  omega

include odd lc hi cover types in
theorem covered_rank {L : Type} (e : L ≃ (↥I → (M))) (z : L)
    (read : ∀ v : I, e z v = π (φ (North.loc v.val (North.frob v.val))))
    {c : ℕ} (fixed : c₃ E p + S.card * 2 ≤ c) (t : List (Subgroup G)) :
    base^finrank (ZMod p) (stage E p d (π.comp φ) T) ≤
      (schedule p d π e C hc (fun v => MarkedData.width E p v.val)
        (fun _ => width_le_two E p _) c t).cost z := by
  let F := retainedEffective E p d (π.comp φ)
  let U := I.filter fun v => v ∈ F
  have hu : ∀ v ∈ F, v ∉ T → v ∉ S → v ∈ U :=
    fun v hv ht hs => mem_filter.mpr ⟨cover v hv.1 ht hs,hv⟩
  rw [projected_cost]
  apply pow_le_pow_right₀ one_le
  refine (finite_cover p d π E φ lc odd S T U hu).trans (Nat.add_le_add fixed ?_)
  unfold U
  rw [sum_filter,← sum_coe_sort]
  apply sum_le_sum
  intro v _
  have he : v.val ∈ F ↔ positiveLabel p d π (C v) (e z v) := by
    rw [read]
    exact effective_test p d π E φ lc odd v.val (hc v)
      (types v) (hi v.val v.property)
  simp only [he,le_refl]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.finite_cover
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.covered_rank
