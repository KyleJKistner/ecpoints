import Bridge.CommonHistoryGeneratorLabels
import Bridge.CommonHistoryRationalMode

/-!
# Rational conjugacy estimates on all Kummer fibres, including overlapping fields
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.FrobeniusAverage
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record

open ECPoints.Global.NorthBridge (Frob)
open IntermediateField ECPoints.Exclusion.PrimeIdeals

variable (p : Nat.Primes) (n k : ℕ) (hk : k ≤ n+1)
    (B : Finset Nat.Primes) (M : IntermediateField ℚ QB)
    (le : cut (level p n) ≤ M)
    {A : Type*} [Group A] (o : BaseGal p n →* A)
    (cutoff : ∀ x y : BaseGal p n, x.val⁻¹*y.val ∈ M.fixingSubgroup → o x = o y)
    (T : A → Prop) (conj : ∀ x y, T (o (y⁻¹*x*y)) ↔ T (o x))
    (pow : ∀ (x y : BaseGal p n) (δ : GQ) (i j : ℕ),
      (level p n δ).val = (i : ZMod (p.val ^ (n+1))) →
      y.val = δ⁻¹*x.val^i*δ → (o x ^ i) ^ j = o x → (T (o y) ↔ T (o x)))
    (z : Kummer.Labels B (p.val ^ k))

local notation "Ψ" => Kummer.labels p n k hk B
local notation "C₀" => (MonoidHom.range (MonoidHom.prod o Ψ))
local notation "π₀" => (MonoidHom.rangeRestrict (MonoidHom.prod o Ψ))
local notation "Λ" => (fun x : C₀ => Prod.snd (Subtype.val x))
local notation "Θ" => (fun x : C₀ => T (Prod.fst (Subtype.val x)))
local notation "F₀" => Mode.field p k B

variable [Finite A] [NumberField M] [IsGalois ℚ M]
    (rep : (ZMod (p.val ^ (n+1)))ˣ → GQ)
    (sec : ∀ u, level p n (rep u) = u)
    (avoid : Finset Nat.Primes) (hp : p ∈ avoid) (hb : B ⊆ avoid)
    (hun : ∀ q ∉ avoid, Unram M q)
    {a b e₁ e₂ : ℝ} (hab : a ≤ b)
    (h₁ : ∀ v : Nat.Primes → ℕ, ∀ [NumberField (Mode.field p k B v M)]
        [IsGalois ℚ (Mode.field p k B v M)],
        ∀ R : Gal((Mode.field p k B v M)/ℚ) → Prop, Stable R → Generators R →
          PrimeError (Mode.field p k B v M) R a e₁)
    (h₂ : ∀ v : Nat.Primes → ℕ, ∀ [NumberField (Mode.field p k B v M)]
        [IsGalois ℚ (Mode.field p k B v M)],
        ∀ R : Gal((Mode.field p k B v M)/ℚ) → Prop, Stable R → Generators R →
          PrimeError (Mode.field p k B v M) R b e₂)

local notation "Y₀" => (fun x : C₀ => Θ x ∧ Λ x = z)


include le cutoff conj pow sec hp hb hun hab h₁ h₂ in
/-- Every Kummer fibre is handled at the cost of one product-radical
estimate. The second index on the left runs over *all* level markings. -/
theorem rational_count_error :
    |((marks (window a b avoid) Frob (BaseGal p n) rep π₀ Y₀).card:ℝ) -
      (primeMass b - primeMass a) * portionOf Y₀| ≤
      Nat.totient (p.val ^ (n+1)) * (2*(e₁+e₂)+avoid.card) := by
  let _ := Fintype.ofFinite (↥(C₀))
  have he : (Nat.totient (p.val ^ (n+1)):ℝ) =
      (Nat.card (ZMod (p.val ^ (n+1)))ˣ : ℝ) := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  rw [he]
  let _ : DecidableEq (↥B) := fun x y => Classical.propDecidable (x = y)
  apply average (window a b avoid) Frob (BaseGal p n) rep π₀ Y₀
    (test Θ Λ z) (by
      intro x
      refine (test_sum Θ Λ z x).trans ?_
      split <;> rfl)
  intro u
  obtain ⟨v,hv⟩ := factors_test p n k hk B M o cutoff T z u
  let _ := Mode.finite p k B v M
  let _ : NumberField (F₀ v M) := NumberField.of_module_finite ℚ _
  let _ : IsGalois ℚ (F₀ v M) := root_galois _ _ (fun _ h => le
    (level_roots p n k hk _ h)) (Mode.radical_pow p k B v) (Mode.radical_ne p k B v)
  have ker (g : GQ) : g ∈ BaseGal p n ↔ level p n g = 1 := by
    rw [BaseGal,cut_fixing _ (level_lc p n),MonoidHom.mem_ker]
  have unram (q : Nat.Primes) (hq : q ∉ avoid) : Unram (F₀ v M) q :=
    Mode.unram p k B v M q (fun he => hq (he.symm ▸ hp)) (mt (@hb q) hq) (hun q hq)
  refine rational_mode p n (BaseGal p n) (level p n) rep π₀ ker sec
    (o.prod Ψ).rangeRestrict_surjective (F₀ v M)
    (fixingSubgroup_le (le.trans (Mode.le_field _ _ _ _ _))) avoid unram hab
    (h₁ v) (h₂ v) (test Θ Λ z u) (class_test p n k hk B o T conj z u)
    hv ?_ (test_norm Θ Λ z u)
  intro x y δ i j hd hr hb'
  have he : (o x ^ i) ^ j = o x := by
    rw [← map_pow,← map_pow]
    exact (cutoff x ((x^i)^j) (fixingSubgroup_le (Mode.le_field _ _ _ _ _) hb')).symm
  apply test_eq
  · exact pow x y δ i j hd hr he
  · exact congrArg (fun l => Kummer.reading l u)
      (labels_conjugate p n k hk x y δ i hd hr B)

#print axioms rational_count_error

end ECPoints.Conductor.HaarFinite.FrobeniusAverage
