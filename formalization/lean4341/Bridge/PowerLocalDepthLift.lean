import Bridge.PowerLocalConductorDepth
import Bridge.PowerLocalCyclFix
import Bridge.ProcyclicInertiaGeneration

/-!
# A cyclotomic lift at the least local depth

The cyclotomic character at its least sufficient precision gives a global
lift of the inertia character. A locally constant abelian character trivial
on all other inertia groups coincides with this lift. Its possible global
moduli are exactly the positive multiples of the corresponding prime power.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

namespace ECPoints.PowerLocal.ConductorDepth
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Conductor
open Function

variable (p : Nat.Primes)

section Local
variable {G : Type*} [Group G] (f : GQ →* G) (upper : ∃ n, AtDepth p f n)

/-- At any sufficient depth, the inertia character descends uniquely to the
units modulo the indicated prime power, also for exponent zero. -/
theorem factor {k : ℕ} (hk : AtDepth p f k) :
    ∃! w : (ZMod (p.val ^ k))ˣ →* G,
      ∀ i ∈ inertia p, w (cyclPowMap p k (loc p i)) = f (loc p i) := by
  let ρ := (cyclPowMap p k).comp ((loc p).comp (inertia p).subtype)
  have onto : Surjective ρ := by
    intro a
    obtain ⟨i, hi, he⟩ := cyclPowMap_onto_inertia p k a
    exact ⟨⟨i, hi⟩, he⟩
  let F := f.comp ((loc p).comp (inertia p).subtype)
  have ker : ρ.ker ≤ F.ker := fun i hi => hk i.val i.property hi
  let u : {u : inertia p →* G // ρ.ker ≤ u.ker} := ⟨F, ker⟩
  let w := ρ.liftOfSurjective (G₃ := G) onto u
  have hw (i : inertia p) : w (ρ i) = F i :=
    MonoidHom.liftOfRightInverse_comp_apply ρ _ (rightInverse_surjInv onto) u i
  refine ⟨w, fun i hi => hw ⟨i, hi⟩, ?_⟩
  intro t ht
  apply MonoidHom.ext
  intro a
  obtain ⟨i, rfl⟩ := onto a
  exact (ht i.val i.property).trans (hw i).symm

theorem lift_fixing_le_ker {k m : ℕ} (w : (ZMod (p.val ^ k))ˣ →* G)
    (hd : p.val ^ k ∣ m) :
    (Statement.cyclotomicSubfield m).fixingSubgroup ≤ (w.comp (cyclPowMap p k)).ker := by
  intro g hg
  have he : cyclPowMap p k g = 1 := CyclFix.padic p k hd hg
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, he, map_one]

theorem exists_lift :
    ∃ w : (ZMod (p.val ^ depth p f upper))ˣ →* G,
      let z := w.comp (cyclPowMap p (depth p f upper))
      (∀ i ∈ inertia p, z (loc p i) = f (loc p i)) ∧
      IsLocallyConstant z ∧
      (∀ q, p ≠ q → ∀ i ∈ inertia q, z (loc q i) = 1) ∧
      ∀ m : ℕ, 0 < m → p.val ^ depth p f upper ∣ m →
        (Statement.cyclotomicSubfield m).fixingSubgroup ≤ z.ker := by
  obtain ⟨w, hw, _⟩ := factor p f (depth_spec p f upper)
  refine ⟨w, hw, ?_, ?_, fun _ _ hd => lift_fixing_le_ker p w hd⟩
  · exact ((IsLocallyConstant.iff_continuous _).mpr (cyclPowMap_continuous p _)).comp w
  · intro q hq i hi
    rw [MonoidHom.comp_apply, cyclPowMap_unram hq _ hi, map_one]

end Local

section Global
variable {G : Type*} [CommGroup G] (z : GQ →* G) (upper : ∃ n, AtDepth p z n)
  (lc : IsLocallyConstant z) (away : ∀ q, p ≠ q → ∀ i ∈ inertia q, z (loc q i) = 1)

include lc away

/-- A locally constant abelian character supported at p is the global
cyclotomic lift of its inertia restriction at the least local depth. -/
theorem eq_lift_of_away :
    ∃ w : (ZMod (p.val ^ depth p z upper))ˣ →* G,
      z = w.comp (cyclPowMap p (depth p z upper)) := by
  obtain ⟨w, hp, lw, hu, _⟩ := exists_lift p z upper
  let t := w.comp (cyclPowMap p (depth p z upper))
  have htop : (z / t).range ≤ ⊥ := by
    apply InertiaGeneration.range_le _ (lc.div lw)
    rintro q _ ⟨i, hi, rfl⟩
    apply Subgroup.mem_bot.mpr
    change z (loc q i) / t (loc q i) = 1
    apply div_eq_one.mpr
    by_cases e : p = q
    · subst q
      exact (hp i hi).symm
    · exact (away q e i hi).trans (hu q e i hi).symm
  refine ⟨w, MonoidHom.ext fun g => ?_⟩
  exact div_eq_one.mp (Subgroup.mem_bot.mp (htop ⟨g, rfl⟩))

theorem fixing_le_ker_of_away {m : ℕ} (hd : p.val ^ depth p z upper ∣ m) :
    (Statement.cyclotomicSubfield m).fixingSubgroup ≤ z.ker := by
  obtain ⟨w, hw⟩ := eq_lift_of_away p z upper lc away
  exact (congrArg MonoidHom.ker hw).symm ▸ lift_fixing_le_ker p w hd

theorem fixing_le_ker_iff_of_away {m : ℕ} (hm : 0 < m) :
    (Statement.cyclotomicSubfield m).fixingSubgroup ≤ z.ker ↔
      p.val ^ depth p z upper ∣ m :=
  ⟨pow_depth_dvd p z upper hm, fixing_le_ker_of_away p z upper lc away⟩

theorem eq_one_of_depth_zero (h : depth p z upper = 0) : z = 1 := by
  obtain ⟨w, hw⟩ := eq_lift_of_away p z upper lc away
  have : Subsingleton (ZMod (p.val ^ depth p z upper)) :=
    ZMod.subsingleton_iff.mpr (by rw [h, pow_zero])
  refine hw.trans (MonoidHom.ext fun g => ?_)
  rw [MonoidHom.comp_apply, Subsingleton.elim (cyclPowMap p (depth p z upper) g) 1, map_one]
  rfl

end Global
end ECPoints.PowerLocal.ConductorDepth
