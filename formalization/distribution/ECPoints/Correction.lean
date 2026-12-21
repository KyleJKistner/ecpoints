import Mathlib.LinearAlgebra.PiTensorProduct
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-!
# One finite set of corrections for many character sums

This file proves the finite-difference step of Primitive BSD §6 and extends it
to a family of module-valued sums. Local Fourier expansions on finite samples
suffice. The module may be a union of lattices. The arithmetic construction of
that module, the expansions, and the base divisibility bound are inputs.
-/

namespace ECPoints.Correction

noncomputable section

section Differences
variable {X M : Type*} [AddMonoid X] [AddCommGroup M]

/-- Iterate the difference operator in a list of directions.
The empty list gives the original value. -/
def diff (f : X → M) : List X → X → M
  | [], x => f x
  | h :: ds, x => diff f ds (x + h) - diff f ds x

open Classical in
/-- All ordered subsums of a list of steps, including the empty subsum. -/
def shifts : List X → Finset X
  | [] => {0}
  | h :: ds => shifts ds ∪ (shifts ds).image (h + ·)

theorem card_shifts (ds : List X) : (shifts ds).card ≤ 2 ^ ds.length := by
  classical
  induction ds with
  | nil => simp [shifts]
  | cons h ds ih =>
    rw [shifts, List.length_cons, pow_succ, Nat.mul_two]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add ih (Finset.card_image_le.trans ih))

/-- Agreement on the finite translated cube suffices to compute a difference. -/
theorem diff_congr {f g : X → M} (ds : List X) (x : X)
    (h : ∀ b ∈ shifts ds, f (x + b) = g (x + b)) : diff f ds x = diff g ds x := by
  classical
  induction ds generalizing x with
  | nil => simpa [diff] using h 0 (by simp [shifts])
  | cons a ds ih =>
    rw [diff, diff]
    congr 1
    · apply ih
      intro b hb
      rw [add_assoc]
      exact h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (a + ·) hb))
    · exact ih x fun b hb => h _ (Finset.mem_union_left _ hb)

theorem diff_mem (A : AddSubgroup M) {f : X → M} (ds : List X) (x : X)
    (h : ∀ b ∈ shifts ds, f (x + b) ∈ A) : diff f ds x ∈ A := by
  classical
  induction ds generalizing x with
  | nil => simpa [diff] using h 0 (by simp [shifts])
  | cons a ds ih =>
    rw [diff]
    apply A.sub_mem
    · apply ih
      intro b hb
      rw [add_assoc]
      exact h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (a + ·) hb))
    · exact ih x fun b hb => h _ (Finset.mem_union_left _ hb)

/-- A degree bound modulo an additive subgroup gives a single finite set
of shifts that works at every argument. No finiteness of the domain is needed. -/
theorem finite_correction (A : AddSubgroup M) (f : X → M) (t : ℕ)
    (h₀ : f 0 ∉ A) (hbound : ∀ ds : List X, ds.length = t + 1 → diff f ds 0 ∈ A) :
    ∃ B : Finset X, B.card ≤ 2 ^ t ∧ ∀ x, ∃ b ∈ B, f (x + b) ∉ A := by
  classical
  let P : ℕ → Prop := fun j => ∃ ds : List X, ds.length = j ∧ diff f ds 0 ∉ A
  have hz : P 0 := ⟨[], rfl, h₀⟩
  let j := Nat.findGreatest P t
  have hj : j ≤ t := Nat.findGreatest_le _
  obtain ⟨ds, hlen, hd⟩ := Nat.findGreatest_spec (Nat.zero_le t) hz
  have hnext : ¬ P (j + 1) := by
    by_cases hjt : j = t
    · rintro ⟨es, he, hn⟩
      exact hn (hbound es (by rw [he, hjt]))
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self j)
        (Nat.succ_le_of_lt (lt_of_le_of_ne hj hjt))
  refine ⟨shifts ds, (card_shifts ds).trans ?_, ?_⟩
  · rw [hlen]
    exact Nat.pow_le_pow_right (by decide) hj
  intro x
  have hx : diff f (x :: ds) 0 ∈ A := by
    by_contra hn
    exact hnext ⟨x :: ds, by rw [List.length_cons, hlen], hn⟩
  rw [diff, zero_add] at hx
  by_contra! h
  have hmem := A.sub_mem (diff_mem A ds x h) hx
  rw [sub_sub_cancel] at hmem
  exact hd hmem

/-- The exact vanishing version, with no reduction of the target. -/
theorem finite_correction_ne_zero (f : X → M) (t : ℕ)
    (h₀ : f 0 ≠ 0) (hbound : ∀ ds : List X, ds.length = t + 1 → diff f ds 0 = 0) :
    ∃ B : Finset X, B.card ≤ 2 ^ t ∧ ∀ x, ∃ b ∈ B, f (x + b) ≠ 0 :=
  finite_correction ⊥ f t h₀ hbound

end Differences

section Fourier
variable {X R M : Type*} [AddMonoid X] [CommRing R] [AddCommGroup M] [Module R M]

/-- The two properties used of a multiplicative character close to 1. -/
def NearOne (π : R) (χ : X → R) : Prop :=
  (∀ x h, χ (x + h) = χ x * χ h) ∧ ∀ h, π ∣ χ h - 1

/-- On each finite sample of parameters, work at one common conductor.
Neither the number of terms nor the coefficients have to be uniform. -/
def LocallyFourier (π : R) (f : X → M) : Prop :=
  ∀ S : Finset X, ∃ (J : Type) (_ : Fintype J) (χ : J → X → R) (v : J → M),
    (∀ j, NearOne π (χ j)) ∧ ∀ x ∈ S, f x = ∑ j, χ j x • v j

/-- The additive subgroup π^n M, over an arbitrary commutative ring. -/
def multiples (π : R) (n : ℕ) : AddSubgroup M :=
  (LinearMap.range ((π ^ n) • (LinearMap.id : M →ₗ[R] M))).toAddSubgroup

theorem mem_multiples {π : R} {n : ℕ} {v : M} :
    v ∈ multiples π n ↔ ∃ w : M, π ^ n • w = v := by
  change v ∈ LinearMap.range ((π ^ n) • (LinearMap.id : M →ₗ[R] M)) ↔ _
  rw [LinearMap.mem_range]
  rfl

private def weight (χ : X → R) : List X → R
  | [] => 1
  | h :: ds => weight χ ds * (χ h - 1)

private theorem weight_dvd {π : R} {χ : X → R} (hχ : NearOne π χ) (ds : List X) :
    π ^ ds.length ∣ weight χ ds := by
  induction ds with
  | nil => simp [weight]
  | cons h ds ih =>
    rw [List.length_cons, pow_succ, weight]
    exact mul_dvd_mul ih (hχ.2 h)

private theorem diff_wave {π : R} {χ : X → R} (hχ : NearOne π χ) (v : M)
    (ds : List X) (x : X) :
    diff (fun y => χ y • v) ds x = (weight χ ds * χ x) • v := by
  induction ds generalizing x with
  | nil => simp [diff, weight]
  | cons h ds ih =>
    rw [diff, ih, ih, ← sub_smul, hχ.1, weight]
    congr 1
    ring

private theorem diff_sum {J : Type} [Fintype J] (f : J → X → M)
    (ds : List X) (x : X) :
    diff (fun y => ∑ j, f j y) ds x = ∑ j, diff (f j) ds x := by
  induction ds generalizing x with
  | nil => simp only [diff]
  | cons h ds ih =>
    rw [diff, ih, ih, ← Finset.sum_sub_distrib]
    rfl

/-- Each additional difference forces one more factor of π, without division
by the group order or a uniform bound on the size of the Fourier expansion. -/
theorem LocallyFourier.diff_mem_multiples {π : R} {f : X → M}
    (hf : LocallyFourier π f) (ds : List X) (x : X) :
    diff f ds x ∈ multiples π ds.length := by
  classical
  obtain ⟨J, instJ, χ, v, hχ, heq⟩ := hf ((shifts ds).image (x + ·))
  let g : J → X → M := fun j y => χ j y • v j
  have hfg : diff f ds x = diff (fun y => ∑ j, g j y) ds x :=
    diff_congr ds x fun b hb => heq _ (Finset.mem_image_of_mem (x + ·) hb)
  rw [hfg, diff_sum]
  apply sum_mem
  intro j _
  dsimp only [g]
  rw [diff_wave (hχ j), mem_multiples]
  obtain ⟨r, hr⟩ := dvd_mul_of_dvd_left (weight_dvd (hχ j) ds) (χ j x)
  exact ⟨r • v j, by rw [← mul_smul, hr]⟩

/-- A base value detected modulo π^(t+1) produces a bounded correction set. -/
theorem LocallyFourier.correction {π : R} {f : X → M}
    (hf : LocallyFourier π f) (t : ℕ) (h₀ : f 0 ∉ multiples π (t+1)) :
    ∃ B : Finset X, B.card ≤ 2 ^ t ∧
      ∀ x, ∃ b ∈ B, f (x + b) ∉ multiples π (t+1) := by
  apply finite_correction _ f t h₀
  intro ds hds
  simpa only [hds] using hf.diff_mem_multiples ds 0

end Fourier

section Simultaneous
variable {X R : Type*} [AddMonoid X] [CommRing R]
variable {I : Type} [Fintype I] {π : R}

omit [Fintype I] in
private theorem dvd_prod_sub_one (c : I → R) (hc : ∀ i, π ∣ c i - 1)
    (s : Finset I) : π ∣ (∏ i ∈ s, c i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,
      show c i * (∏ j ∈ s, c j) - 1 =
        c i * ((∏ j ∈ s, c j) - 1) + (c i - 1) by ring]
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := hc i
    exact ⟨c i * a + b, by rw [ha, hb]; ring⟩

theorem NearOne.prod (χ : I → X → R) (hχ : ∀ i, NearOne π (χ i)) :
    NearOne π (fun x => ∏ i, χ i x) := by
  constructor
  · intro x h
    simp only
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (hχ i).1 x h
  · intro x
    exact dvd_prod_sub_one (fun i => χ i x) (fun i => (hχ i).2 x) _

variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
variable {W : Type*} [AddCommGroup W] [Module R W]
variable {f : ∀ i, X → V i}

/-- Finite multilinear combinations retain the local Fourier property. -/
theorem multilinear_fourier (P : MultilinearMap R V W)
    (hf : ∀ i, LocallyFourier π (f i)) :
    LocallyFourier π (fun x => P (fun i => f i x)) := by
  classical
  intro S
  choose J instJ χ v hχ heq using fun i => hf i S
  letI : ∀ i, Fintype (J i) := instJ
  refine ⟨(∀ i, J i), inferInstance, (fun r x => ∏ i, χ i (r i) x),
    (fun r => P (fun i => v i (r i))), ?_, ?_⟩
  · intro r
    exact NearOne.prod (fun i => χ i (r i)) (fun i => hχ i (r i))
  intro x hx
  have step : (fun i => f i x) = (fun i => ∑ j, χ i j x • v i j) :=
    funext fun i => heq i x hx
  dsimp only
  rw [step, P.map_sum (fun i j => χ i j x • v i j)]
  exact Finset.sum_congr rfl fun r _ =>
    P.map_smul_univ (fun i => χ i (r i) x) (fun i => v i (r i))

/-- The same shift makes every component nonzero. It also retains a witness
modulo the original power of π for the combined value. -/
theorem simultaneous_correction (P : MultilinearMap R V W)
    (hf : ∀ i, LocallyFourier π (f i)) (t : ℕ)
    (h₀ : P (fun i => f i 0) ∉ multiples π (t+1)) :
    ∃ B : Finset X, B.card ≤ 2 ^ t ∧ ∀ x, ∃ b ∈ B,
      P (fun i => f i (x + b)) ∉ multiples π (t+1) ∧ ∀ i, f i (x + b) ≠ 0 := by
  obtain ⟨B, hB, hcorrect⟩ := (multilinear_fourier P hf).correction t h₀
  refine ⟨B, hB, ?_⟩
  intro x
  obtain ⟨b, hb, hnon⟩ := hcorrect x
  refine ⟨b, hb, hnon, ?_⟩
  intro i hi
  apply hnon
  rw [P.map_coord_zero i hi]
  exact AddSubgroup.zero_mem _

/-- In particular, take the pure tensor of all the character sums. The
hypothesis is precisely a bound on divisibility of the tensor at zero. -/
theorem tensor_correction (hf : ∀ i, LocallyFourier π (f i)) (t : ℕ)
    (h₀ : PiTensorProduct.tprod R (fun i => f i 0) ∉ multiples π (t+1)) :
    ∃ B : Finset X, B.card ≤ 2 ^ t ∧ ∀ x, ∃ b ∈ B, ∀ i, f i (x + b) ≠ 0 := by
  obtain ⟨B, hB, hcorrect⟩ := simultaneous_correction (PiTensorProduct.tprod R) hf t h₀
  refine ⟨B, hB, ?_⟩
  intro x
  obtain ⟨b, hb, _, hall⟩ := hcorrect x
  exact ⟨b, hb, hall⟩

/-- A product of ordinary linear evaluations can witness the base
nondivisibility. One need not compute a basis of the tensor product. -/
theorem tensor_detected (ℓ : ∀ i, V i →ₗ[R] R) (v : ∀ i, V i) (n : ℕ)
    (h : ¬ (π ^ n ∣ ∏ i, ℓ i (v i))) :
    PiTensorProduct.tprod R v ∉ multiples π n := by
  let P : MultilinearMap R V R := (MultilinearMap.mkPiAlgebra R I R).compLinearMap ℓ
  let L := PiTensorProduct.lift P
  intro hm
  obtain ⟨w, hw⟩ := mem_multiples.mp hm
  have heq : L (PiTensorProduct.tprod R v) = ∏ i, ℓ i (v i) := by
    dsimp only [L]
    rw [PiTensorProduct.lift.tprod]
    rfl
  apply h
  exact ⟨L w, by rw [← heq, ← hw, map_smul, smul_eq_mul]⟩

/-- When parameters are finitely supported, the correction leaves every
coordinate outside a single fixed finite set unchanged. The coordinates need
not separate parameters, and may satisfy global relations. -/
theorem correct_off_finite_set {Q A : Type*} [AddMonoid A]
    (coordinate : Q → X →+ A)
    (support : ∀ x, ∃ S : Finset Q, ∀ q ∉ S, coordinate q x = 0)
    (hf : ∀ i, LocallyFourier π (f i)) (t : ℕ)
    (h₀ : PiTensorProduct.tprod R (fun i => f i 0) ∉ multiples π (t+1)) :
    ∃ S : Finset Q, ∀ x : X, ∃ y : X,
      (∀ q ∉ S, coordinate q y = coordinate q x) ∧ ∀ i, f i y ≠ 0 := by
  classical
  obtain ⟨B, _, hB⟩ := tensor_correction hf t h₀
  choose U hU using support
  refine ⟨B.biUnion U, ?_⟩
  intro x
  obtain ⟨b, hb, hall⟩ := hB x
  refine ⟨x + b, ?_, hall⟩
  intro q hq
  have hn : q ∉ U b := fun h => hq (Finset.mem_biUnion.mpr ⟨b, hb, h⟩)
  rw [map_add, hU b q hn, add_zero]

end Simultaneous

end
end ECPoints.Correction
