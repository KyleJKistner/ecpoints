import Bridge.PowerStage
import Bridge.ProcyclicInertiaGeneration

/-!
# Effectiveness from the known conductor characters

The order of the projected inertia at a selected prime controls all
values of its conductor factor by generation by rational inertia.
At step i the current and all later factors are killed by that order.
The previous factors therefore decide the final effectiveness test.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 195000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal
open ECPoints.Global.NorthBridge
open Selmer Primitive ContinuousFibre Filter MarkedData
open scoped Topology Classical

variable (p : Nat.Primes) (d : ℕ) (α : North.GQ →* Multiplicative (ZMod (p.val^(d+1))))
local notation "C" => Multiplicative (ZMod (p.val^(d+1)))
variable (ι : Type) [Fintype ι] [LinearOrder ι]

/-- A seed containing all unselected factors, and a list of individual
conductor factors in decreasing order of projected inertia size. -/
structure Schedule where
  place : ι → Nat.Primes
  distinct : Function.Injective place
  seed : North.GQ →* (C)
  factor : ι → North.GQ →* (C)
  seed_lc : IsLocallyConstant seed
  factor_lc : ∀ i, IsLocallyConstant (factor i)
  off : ∀ i g, g ∈ North.inertia (place i) → seed (North.loc (place i) g) = 1
  supported : ∀ i, Unramified {place i} (factor i)
  total : α = seed * ∏ i, factor i
  degree : ι → ℕ
  decreasing : Antitone degree
  size : ∀ i, Nat.card (inertiaImage p d α (place i)) = p.val ^ degree i

theorem power_value {j : ℕ} (hj : j ≤ d + 1) (x : (C)) :
    x ^ (p.val ^ j) = 1 ↔ p.val ^ (d+1-j) ∣ x.toAdd.val := by
  have e : ((p.val ^ j * x.toAdd.val : ℕ) : ZMod (p.val^(d+1))) =
      ((p.val ^ j : ℕ) : ZMod (p.val^(d+1))) * x.toAdd := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [← Multiplicative.toAdd.injective.eq_iff,toAdd_pow,
    toAdd_one,nsmul_eq_mul,← e,ZMod.natCast_eq_zero_iff]
  conv_lhs => lhs; rw [← Nat.add_sub_of_le hj,pow_add]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (pow_pos p.property.pos _),
    fun h => Nat.mul_dvd_mul_left _ h⟩

namespace Schedule
variable {p d α ι} (S : Schedule p d α ι)

def portion (J : Finset ι) : North.GQ →* (C) :=
  S.seed * ∏ i ∈ J, S.factor i

/-- The character known immediately before i, evaluated globally. -/
def prior (i : ι) : North.GQ →* (C) :=
  S.portion (Finset.univ.filter (fun j => j < i))

theorem portion_lc (J : Finset ι) : IsLocallyConstant (S.portion J) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h : ∀ᶠ g' in 𝓝 g, ∀ i, S.factor i g' = S.factor i g :=
    eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp (S.factor_lc i) g
  filter_upwards [h,(IsLocallyConstant.iff_eventually_eq _).mp S.seed_lc g] with x hx he
  simp only [portion,MonoidHom.mul_apply,MonoidHom.finsetProd_apply,he,hx]

theorem prior_lc (i : ι) : IsLocallyConstant (S.prior i) := S.portion_lc _

include S in
theorem constant : IsLocallyConstant α := by
  rw [S.total]
  exact S.portion_lc Finset.univ

theorem on_inertia (i : ι) (g : GLoc (S.place i)) (hg : g ∈ inertia (S.place i)) :
    α (North.loc (S.place i) g) = S.factor i (North.loc (S.place i) g) := by
  have h := DFunLike.congr_fun S.total (North.loc (S.place i) g)
  rw [MonoidHom.mul_apply,S.off i g hg,one_mul,MonoidHom.finsetProd_apply,
    Finset.prod_eq_single_of_mem i (Finset.mem_univ i)] at h
  · exact h
  · intro j _ ne
    exact S.supported j _ (fun eq => ne (S.distinct eq.symm)) g hg

theorem range_factor (i : ι) :
    (S.factor i).range = inertiaImage p d α (S.place i) := by
  apply le_antisymm
  · rw [ECPoints.InertiaGeneration.range_eq _ (S.factor_lc i)]
    apply iSup_le
    intro q
    rintro _ ⟨g,hg,rfl⟩
    by_cases h : q = S.place i
    · subst q
      exact ⟨g,hg,S.on_inertia i g hg⟩
    · rw [MonoidHom.comp_apply,S.supported i _ h g hg]
      exact Subgroup.one_mem _
  · rintro _ ⟨g,hg,rfl⟩
    exact ⟨North.loc _ g,(S.on_inertia i g hg).symm⟩

theorem degree_le (i : ι) : S.degree i ≤ d+1 := by
  have h := Nat.card_le_card_of_injective _ (inertiaImage p d α (S.place i)).subtype_injective
  rw [S.size,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod] at h
  exact (Nat.pow_le_pow_iff_right p.property.one_lt).mp h

theorem factor_power (i : ι) (g : GQ) : (S.factor i g) ^ (p.val ^ S.degree i) = 1 := by
  have h : Nat.card (S.factor i).range = p.val ^ S.degree i := by
    rw [S.range_factor,S.size]
  rw [← h]
  exact congrArg Subtype.val (pow_card_eq_one' (x := (S.factor i).rangeRestrict g))

/-- The current and later factors do not affect the test at i. -/
theorem prior_power (i : ι) (g : GQ) :
    (α g) ^ (p.val ^ S.degree i) = (S.prior i g) ^ (p.val ^ S.degree i) := by
  have h := DFunLike.congr_fun S.total g
  rw [h,prior,portion,MonoidHom.mul_apply,MonoidHom.mul_apply,mul_pow,mul_pow,
    MonoidHom.finsetProd_apply,MonoidHom.finsetProd_apply,← Finset.prod_pow,← Finset.prod_pow]
  congr 1
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro j hj hn
  have le : i ≤ j := le_of_not_gt (fun lt => hn (Finset.mem_filter.mpr ⟨hj,lt⟩))
  obtain ⟨a,ha⟩ := pow_dvd_pow p.val (S.decreasing le)
  rw [ha,pow_mul,S.factor_power,one_pow]

theorem prior_trivial (i : ι) {j : ι} (h : i ≤ j)
    (g : GLoc (S.place j)) (hg : g ∈ inertia (S.place j)) :
    S.prior i (North.loc (S.place j) g) = 1 := by
  rw [prior,portion,MonoidHom.mul_apply,S.off j g hg,one_mul,MonoidHom.finsetProd_apply]
  apply Finset.prod_eq_one
  intro t ht
  have lt := (Finset.mem_filter.mp ht).2
  exact S.supported t _ (fun e => (ne_of_lt (lt.trans_le h)) (S.distinct e.symm)) g hg

theorem portion_away (J : Finset ι) {v : Nat.Primes} (hv : v ∉ Set.range S.place)
    (g : GLoc v) (hg : g ∈ inertia v) :
    S.portion J (North.loc v g) = S.seed (North.loc v g) := by
  rw [portion,MonoidHom.mul_apply,MonoidHom.finsetProd_apply,Finset.prod_eq_one,mul_one]
  intro i _
  exact S.supported i _ (fun h => hv ⟨i,h.symm⟩) g hg

theorem prior_image (i : ι) {v : Nat.Primes} (hv : v ∉ Set.range S.place) :
    inertiaImage p d (S.prior i) v = inertiaImage p d α v := by
  have eq (g : GLoc v) (hg : g ∈ inertia v) :
      S.prior i (North.loc v g) = α (North.loc v g) := by
    have h := DFunLike.congr_fun S.total (North.loc v g)
    rw [h]
    exact (S.portion_away _ hv g hg).trans (S.portion_away Finset.univ hv g hg).symm
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,hg,(eq g hg).symm⟩
  · rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,hg,eq g hg⟩

theorem prior_surjective (i : ι) {v : Nat.Primes} (hv : v ∉ Set.range S.place)
    (full : inertiaImage p d α v = ⊤) : Function.Surjective (S.prior i) := by
  intro x
  have h : x ∈ inertiaImage p d (S.prior i) v := by rw [S.prior_image i hv,full]; trivial
  obtain ⟨g,_,e⟩ := h
  exact ⟨North.loc v g,e⟩

def decision (i : ι) : Prop :=
  p.val ^ (d+1-S.degree i) ∣ (S.prior i (North.loc (S.place i) (North.frob (S.place i)))).toAdd.val

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (odd : 3 ≤ p.val)

include odd in
theorem effective_test (i : ι) (active_i : S.place i ∈ active E p α)
    (f : GLoc (S.place i)) (hf : Froben (S.place i) f) :
    S.place i ∈ retainedEffective E p d α ↔
      p.val ^ (d+1-S.degree i) ∣ (S.prior i (North.loc (S.place i) f)).toAdd.val := by
  let K := Coef.standard p.val d
  have h : p.val ^ (d+1) = p.val ^ (d+1-S.degree i) * p.val ^ S.degree i := by
    rw [← pow_add,Nat.sub_add_cancel (S.degree_le i)]
  rw [effective_iff E p _ d K α S.constant odd active_i (S.size i) f hf,effective,
    order_test K.C h (pow_pos p.property.pos _) K.primitive,
    ← power_value p d (S.degree_le i),S.prior_power,power_value p d (S.degree_le i)]

include odd in
theorem decision_iff (i : ι) (active_i : S.place i ∈ active E p α) :
    S.decision i ↔ S.place i ∈ retainedEffective E p d α :=
  (S.effective_test E odd i active_i _ (North.froben_frob _)).symm

end Schedule
end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.Schedule.prior_power
#print axioms ECPoints.PowerLocal.Schedule.prior_trivial
#print axioms ECPoints.PowerLocal.Schedule.prior_surjective
#print axioms ECPoints.PowerLocal.Schedule.effective_test
#print axioms ECPoints.PowerLocal.Schedule.decision_iff
