import MRField.SplitType
import MRField.UniformChoice

/-!
# Simultaneous replacement of all the older Frobenius labels

Here the old Hecke character is arbitrary of exponent dividing n.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical


namespace Auxiliary
open Local Place Finset IntermediateField Frobenius
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n : ℕ} [NeZero n] {F : Finset Kˣ} {r : Nat.Primes}

variable {ζ : L} {S : Finset (FinPlace K)} {u : Set Nat.Primes}
open Ray

open Primes Prime.PIT
variable {h : K ≤ L} {v : FinPlace K}

open Primes.Cells Sites Euler Ray Symbols
variable {A : Type} (s : Setup h n) {c : Atom K n → A}
  {U X a b : ℝ} {i j J : ℕ} {I : Type} [Fintype I]
  {t : I → FinPlace K} {α : I → Kˣ}

open scoped BigOperators
variable {s} {ψ : Hecke K}

def labels (t : I → FinPlace K) (α : I → Kˣ) (ψ : Hecke K) (d : I) :=
  label (t d) (α d) ψ

theorem offsets (t : I → FinPlace K) (α : I → Kˣ) (hψ : ψ ^ n = 1) :
    ∃ y : GroupOf I n, values y = labels t α ψ := by
  let l (d : I) := (label (t d) (α d)).toHomUnits
  have hn (d : I) : l d ψ ^ n = 1 := by rw [← map_pow,hψ,map_one]
  exact ⟨fun d => ⟨l d ψ,hn d⟩,rfl⟩

theorem translate (hn : 1 < n) (hu : 0 < U)
    (ho : Other s.S t U X i j) (ha : ∀ d, Pole s.S (t d) (α d))
    (w : Opening (kind s c) s.S U i j none)
    {y : GroupOf I n} (he : values y = labels t α ψ) :
    labels t α (ψ * s.s.lift w.val.1 w.val.2) = values (y / atSlot n α w) := by
  funext d
  rw [labels,map_mul,transfer_label hn hu ho ha w d,← div_eq_mul_inv]
  change labels t α ψ d / _ = _
  rw [← he]
  exact (Units.val_div_eq_div_val _ _).symm

theorem replace (hn : 1 < n) (hs : Scale s.S L n U X a i)
    [Fintype (Opening (kind s c) s.S U i j none)] (ho : Other s.S t U X i j)
    (hI : (Fintype.card I:ℝ) ≤ a*i) (ha : ∀ d, Pole s.S (t d) (α d))
    (hψ : ψ ^ n = 1)
    (f : (I → qbar) → ℝ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
    |(𝔼 w : Opening (kind s c) s.S U i j none,
        f (labels t α (ψ * s.s.lift w.val.1 w.val.2))) -
      𝔼 y : GroupOf I n, f (values y)| ≤ 8*width i := by
  obtain ⟨y,he⟩ := offsets t α hψ
  simp_rw [translate hn (zero_lt_one.trans_le hs.lower) ho ha _ he]
  have hL := law (c := c) hn hs ho hI ha
  exact hL.replace y (fun r => f (values r)) fun _ => hf _

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.replace
