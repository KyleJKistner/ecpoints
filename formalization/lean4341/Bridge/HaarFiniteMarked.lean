import Bridge.HaarFiniteFull

/-!
# From tame coordinates to the marked conductor sieve

Two finite injections suffice. The lower bound uses only the full tame
tuples. In the upper bound the wild choices may be encoded in any fixed
finite type, and every tame label must belong to the actual inertia image.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open Filter Topology ECPoints.Statement
open scoped Classical
attribute [local instance] isGalois_fixedField

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {W : Type}

structure Comparison (G : Type) [CommGroup G] [Fintype G] (S : PrimeSet) (W : Type) where
  lower : ∀ X : ℝ, {x : Sample G S X // Full x} ↪ ↥(MarkedSpace G X)
  upper : ∀ X : ℝ, ↥(MarkedSpace G X) ↪ W × Sample G S X
  inertia_mem : ∀ X (φ : ↥(MarkedSpace G X)) (q : ↥(upper X φ).2.1.val.primeFactors),
    ((upper X φ).2.2 q).val ∈ (inertia (prime q)).map (φ.val.1.comp (loc (prime q)))

def missing (T : PrimeSet) (g : G) (φ : MarkedExt G) : Prop :=
  ∀ q ∈ T, g ∉ Marked.inertiaImage (galEquiv φ) q

namespace Comparison
variable (C : Comparison G S W)

theorem misses {X : ℝ} {φ : ↥(MarkedSpace G X)} {T : PrimeSet} {g : G}
    (h : missing T g φ.val) : MissAt T g (C.upper X φ).2 := by
  intro q hq he
  apply h _ hq
  rw [marked_inertiaImage_eq]
  exact Subgroup.zpowers_le.mpr (C.inertia_mem X φ q) he

def upperMissing (T : PrimeSet) (g : G) (X : ℝ) :
    {φ : ↥(MarkedSpace G X) // missing T g φ.val} ↪
    W × {x : Sample G S X // MissAt T g x} where
  toFun φ := ⟨(C.upper X φ.val).1,(C.upper X φ.val).2,C.misses φ.property⟩
  inj' := by
    intro x y h
    have he := congrArg (fun z : W × {x : Sample G S X // MissAt T g x} =>
      (z.1,z.2.val)) h
    exact Subtype.ext ((C.upper X).injective he)

variable [Fintype W]

include C in
theorem missing_bound (T : PrimeSet) {g : G} (hg : g ≠ 1)
    (hT : ∀ q ∈ T, q ∉ sieveExclude G S ∧ (q.val : ZMod (Monoid.exponent G)) = 1)
    (X : ℝ) :
    (Nat.card {φ : ↥(MarkedSpace G X) // missing T g φ.val} : ℝ) ≤
      (Fintype.card W : ℝ) * A_sum G S (Nat.totient (orderOf g) : ℝ) T X := by
  have h := Nat.card_le_card_of_injective _ (C.upperMissing T g X).injective
  rw [Nat.card_eq_fintype_card (α := W × _), Fintype.card_prod] at h
  calc
    _ ≤ ((Fintype.card W * Fintype.card {x : Sample G S X // MissAt T g x} : ℕ) : ℝ) :=
      Nat.cast_le.mpr h
    _ ≤ _ := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (missAt_le S T hg hT X) (Nat.cast_nonneg _)

include C in
theorem lower_bound [Nontrivial G] :
    ∀ᶠ X : ℝ in atTop, 0 < D_sum G S X ∧
      D_sum G S X / 2 ≤ (Nat.card (MarkedSpace G X) : ℝ) := by
  filter_upwards [eventually_half G S] with X hx
  have : Finite (MarkedSpace G X) := Finite.of_injective _ (C.upper X).injective
  have h := Nat.card_le_card_of_injective _ (C.lower X).injective
  rw [Nat.card_eq_fintype_card] at h
  exact ⟨hx.1, hx.2.trans (Nat.cast_le.mpr h)⟩

theorem mass_bound [Nontrivial G] (T : PrimeSet) {g : G} (hg : g ≠ 1)
    (hT : ∀ q ∈ T, q ∉ sieveExclude G S ∧ (q.val : ZMod (Monoid.exponent G)) = 1)
    (c : Comparison G S W) :
    ∀ᶠ X : ℝ in atTop, uniformProb (MarkedSpace G X) (missing T g) ≤
      (2 * (Fintype.card W : ℝ)) *
        (A_sum G S (Nat.totient (orderOf g) : ℝ) T X / D_sum G S X) := by
  filter_upwards [c.lower_bound] with X hx
  obtain ⟨hD,hL⟩ := hx
  have hm := c.missing_bound T hg hT X
  have hpos : 0 < D_sum G S X / 2 := half_pos hD
  unfold uniformProb
  refine le_trans (div_le_div₀ (le_trans (Nat.cast_nonneg _) hm) hm hpos hL) ?_
  exact le_of_eq (by ring)

def sieve [Nontrivial G] [Nonempty W] (c : Comparison G S W)
    (kw : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f) :
    ConductorSieveHyp G where
  kw := kw
  nonempty := by
    filter_upwards [c.lower_bound] with X hx
    have h : 0 < (Nat.card (MarkedSpace G X) : ℝ) :=
      (half_pos hx.1).trans_le hx.2
    exact Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp (Nat.cast_pos.mp h)).1
  exclude := S
  const := (exists_hasLogPowerAsymptotic_D_sum G S).choose
  asymptotic := (exists_hasLogPowerAsymptotic_D_sum G S).choose_spec
  gens := Finset.univ.erase 1
  gens_closure := by
    apply eq_top_iff.mpr
    intro g _
    by_cases h : g = 1
    · rw [h]
      exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
  gens_ne_one := fun _ h => (Finset.mem_erase.mp h).1
  sieve_bound := by
    intro g hg
    refine ⟨2 * (Fintype.card W : ℝ), by positivity, fun T hT => ?_⟩
    filter_upwards [mass_bound T (Finset.mem_erase.mp hg).1 hT c] with X hx
    rw [uniformProb_eq_mass (markedSpace_finite kw X)] at hx
    exact hx

end Comparison
end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.Comparison.missing_bound
#print axioms ECPoints.Conductor.HaarFinite.Tame.Comparison.lower_bound
#print axioms ECPoints.Conductor.HaarFinite.Tame.Comparison.sieve
