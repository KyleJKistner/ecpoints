import MRField.SlotLayer

/-! # The option set as an exact restriction of the degree-one sample -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical
namespace Auxiliary
open Local Place Finset IntermediateField Frobenius Ray Primes
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n m : ℕ} [NeZero n] [NeZero m] {r : Nat.Primes}
open Primes.Cells Sites Euler Ray Symbols
variable {h : K ≤ L} {h' : K ≤ M} {s : Setup h m}
  {U X a : ℝ} {i j J : ℕ} {I : Type} [Fintype I] {t : I → FinPlace K}

abbrev Available (s : Setup h m) (h' : K ≤ M) (n : ℕ) (U : ℝ) (i j : ℕ) :=
  Opening (levelTag (m := m) h' n) s.S U i j true

def keep {h' : K ≤ M} (cut : Bool) (w : Available s h' n U i j) :=
  excludeSplit h cut w.val.1

variable {b : Kind ℕ} {cut : Bool} (w : layer s h' n b cut)
  (hu : 0 < U)

def layer.equiv (w : layer s h' n b cut) (hu : 0 < U) (i j : ℕ) :
    {x : Available s h' n U i j // keep cut x} ≃ Opening (kind s byOrder) s.S U i j b where
  toFun z := ⟨z.val.val,(w.options_eq hu _ z.val.prop.2).mpr ⟨z.val.prop.1,z.prop⟩,z.val.prop.2⟩
  invFun z :=
    let k := (w.options_eq hu _ z.prop.2).mp z.prop.1
    ⟨⟨z.val,k.1,z.prop.2⟩,k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem level_iff (h' : K ≤ M) (x : Atom K m) :
    letI := incAlg h'
    levelTag h' n x = true ↔ cleanLetter M n x := by
  exact level_read h' x

theorem level_degree {x : Atom K m} (hu : 0 < U)
    (hx : tag (levelTag h' n) U i x = Sum.inr (j,true)) :
    x.1.f = 1 ∧ U < q x.1 ∧ bin U i (q x.1) = j := by
  let _ := incAlg h'
  obtain ⟨h₁,h₂,h₃⟩ := (options _ hu _ _ _ _).mp hx
  obtain ⟨⟨v,hv,hf⟩,_⟩ := (level_iff h' x).mp h₃
  exact ⟨by rw [← hv];exact Primes.downstairs _ _ hf,(bin_iff hu).mpr ⟨h₁,h₂⟩⟩

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.layer.equiv
#print axioms MRField.Auxiliary.level_degree
