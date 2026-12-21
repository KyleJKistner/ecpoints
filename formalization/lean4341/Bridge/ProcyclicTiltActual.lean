import Bridge.ProcyclicTiltSchedule
import Bridge.PowerInitial

/-!
# The observable width cost for an actual projected character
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

open ECPoints.Global.NorthBridge OAI.NumberTheory.RankCircuits.XL North Selmer
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (φ : North.GQ →* G)
    (lc : IsLocallyConstant (π.comp φ)) (odd : 3 ≤ p.val)

omit [Fintype G] in
theorem mapped (q : Nat.Primes) :
    ((North.inertia q).map (φ.comp (North.loc q))).map π =
      inertiaImage p d (π.comp φ) q := by
  rw [Subgroup.map_map]
  rfl

include odd lc in
theorem effective_test (q : Nat.Primes) {C : Subgroup G}
    (hc : C ∈ Margin.active π)
    (type_at : (North.inertia q).map (φ.comp (North.loc q)) = C)
    (act : q ∈ MarkedData.active E p (π.comp φ)) :
    q ∈ retainedEffective E p d (π.comp φ) ↔
      positiveLabel p d π C (π (φ (North.loc q (North.frob q)))) := by
  obtain ⟨k,_,le,card,_⟩ := level p d π hc
  have card' : Nat.card (inertiaImage p d (π.comp φ) q) = p.val^k := by
    rw [← mapped p d π φ q,type_at,card]
  let K := Coef.standard p.val d
  rw [ECPoints.PowerLocal.effective_iff E p q d K _ lc odd act card' _ (North.froben_frob _),
    positiveLabel,card,power_value p d le]
  exact (Sampling.effective_root p (d+1) k le K.primitive _).symm


open Module
variable (T : Set Nat.Primes) (I : Finset Nat.Primes)
    (hi : ∀ v, v ∈ I ↔ v ∈ MarkedData.active E p (π.comp φ) ∧ v ∉ T)
    (C : I → Subgroup G) (hc : ∀ v, C v ∈ Margin.active π)
    (types : ∀ v : I, (North.inertia v.val).map (φ.comp (North.loc v.val)) = C v)

include odd lc hi types in
theorem old_rank {L : Type} (e : L ≃ (↥I → (M))) (z : L)
    (read : ∀ v : I, e z v = π (φ (North.loc v.val (North.frob v.val))))
    {c : ℕ} (fixed : c₃ E p ≤ c) (t : List (Subgroup G)) :
    base^finrank (ZMod p) (stage E p d (π.comp φ) T) ≤
      (schedule p d π e C hc (fun v => MarkedData.width E p v.val)
        (fun _ => width_le_two E p _) c t).cost z := by
  let F := retainedEffective E p d (π.comp φ)
  let U := I.filter fun v => v ∈ F
  have hu (v) : v ∈ U ↔ v ∈ F \ T := by
    rw [mem_filter,hi]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1⟩⟩
  rw [projected_cost]
  apply pow_le_pow_right₀ one_le
  refine (initial_cost E p d _ lc odd T U hu).trans (Nat.add_le_add fixed ?_)
  unfold U
  rw [sum_filter,← sum_coe_sort]
  apply sum_le_sum
  intro v _
  have he : v.val ∈ F ↔ positiveLabel p d π (C v) (e z v) := by
    rw [read]
    exact effective_test p d π E φ lc odd v.val (hc v)
      (types v) ((hi v.val).mp v.property).1
  simp only [he,le_refl]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.mapped
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.effective_test
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.old_rank
