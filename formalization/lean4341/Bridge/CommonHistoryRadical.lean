import Bridge.CommonHistoryAbsolute

/-!
# One product radical suffices to test each marked Fourier coefficient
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
open IntermediateField

variable (p : Nat.Primes) (n k : ℕ) (hk : k ≤ n+1)
    (B : Finset Nat.Primes) (M : IntermediateField ℚ QB)
    (le : cut (level p n) ≤ M)
    {A : Type*} [Group A] (o : BaseGal p n →* A)
    (cutoff : ∀ x y : BaseGal p n, x.val⁻¹*y.val ∈ M.fixingSubgroup → o x = o y)
    (T : A → Prop) (conj : ∀ x y, T (o (y⁻¹*x*y)) ↔ T (o x))
    (z : Kummer.Labels B (p.val ^ k))

local notation "Ψ" => Kummer.labels p n k hk B
local notation "C₀" => (MonoidHom.range (MonoidHom.prod o Ψ))
local notation "π₀" => (MonoidHom.rangeRestrict (MonoidHom.prod o Ψ))
local notation "Λ" => (fun x : C₀ => Prod.snd (Subtype.val x))
local notation "Θ" => (fun x : C₀ => T (Prod.fst (Subtype.val x)))
local notation "F₀" => Mode.field p k B

include conj in
theorem class_test (u : B → Fin (p.val ^ k)) (x y : BaseGal p n) :
    test Θ Λ z u (π₀ (y⁻¹*x*y)) = test Θ Λ z u (π₀ x) := by
  apply test_eq
  · exact conj _ _
  · change Kummer.reading (Ψ (y⁻¹*x*y)) u = Kummer.reading (Ψ x) u
    rw [map_mul,map_mul,map_inv,mul_comm (_ * Ψ x),← mul_assoc,mul_inv_cancel,one_mul]

theorem read_test (u : B → Fin (p.val ^ k)) :
    ∃ v : Nat.Primes → ℕ, ∀ x : BaseGal p n,
      Kummer.reading (Ψ x) u = Mode.value p k B v x.val := by
  let w (q : Nat.Primes) : Fin (p.val ^ k) := if h : q ∈ B then u ⟨q,h⟩ else 0
  have hw : (fun i : B => w i.val) = u := by
    funext i
    simp [w,i.property]
  exact ⟨fun q => (w q).val,fun x => by simpa only [hw] using Kummer.labels_mode p n k hk B w x⟩

include cutoff in
theorem factors_test (u : B → Fin (p.val ^ k)) :
    ∃ v : Nat.Primes → ℕ, ∀ x y : BaseGal p n,
      x.val⁻¹*y.val ∈ (F₀ v M).fixingSubgroup →
      test Θ Λ z u (π₀ x) = test Θ Λ z u (π₀ y) := by
  obtain ⟨v,hw⟩ := read_test p n k hk B u
  refine ⟨v,?_⟩
  intro x y h
  obtain ⟨hl,hv⟩ := (Mode.factors p k B v M _ _).mp h
  apply test_eq
  · exact iff_of_eq (congrArg T (cutoff x y hl))
  · exact (hw x).trans (hv.trans (hw y).symm)

#print axioms class_test
#print axioms factors_test

end ECPoints.Conductor.HaarFinite.FrobeniusAverage
