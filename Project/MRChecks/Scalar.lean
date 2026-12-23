import MRChecks.Fourier
/-!
# One cyclic quotient for each mode

The input estimates count a row of a bounded quotient together with
ONE linear combination of readings. We derive the hypothesis of the
column estimate for a group of readings of arbitrary rank.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Scalar
open Finset MRChecks.Fourier
open scoped BigOperators

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]

def dot (v : ι → ZMod n) : (ι → ZMod n) →+ ZMod n where
  toFun a := ∑ i, v i * a i
  map_zero' := by simp
  map_add' x y := by simp [mul_add,sum_add_distrib]

def basic (n : ℕ) [NeZero n] : AddChar (ZMod n) ℂ := AddChar.zmodAddEquiv 1

def character (v : ι → ZMod n) : AddChar (ι → ZMod n) ℂ :=
  (basic n).compAddMonoidHom (dot v)

theorem scalar (x y : ZMod n) :
    basic n (x * y) = AddChar.zmodAddEquiv x y := by
  change ((AddChar.zmod n 1 (x*y) : Circle) : ℂ) = ((AddChar.zmod n x y : Circle) : ℂ)
  simp [AddChar.zmod]

theorem separate [DecidableEq ι] (i : ι) (v : ι → ZMod n) (t : ZMod n) :
    character v (Pi.single i t) = AddChar.zmodAddEquiv (v i) t := by
  change basic n (∑ j, v j * (Pi.single i t : ι → ZMod n) j) = _
  rw [sum_eq_single i]
  · simpa using scalar (v i) t
  · intro j _ off
    simp [Pi.single_eq_of_ne off]
  · simp

theorem all : Function.Surjective (character (ι := ι) (n := n)) := by
  classical
  have inj : Function.Injective (character (ι := ι) (n := n)) := by
    intro x y eq
    funext i
    apply AddChar.zmodAddEquiv.injective
    ext t
    rw [← separate, ← separate, eq]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,AddChar.card_eq.symm⟩).surjective

variable [DecidableEq ι]

def column (f : (ι → ZMod n) → ℝ) (v : ι → ZMod n) (t : ZMod n) : ℝ :=
   ∑ a, if dot v a = t then f a else 0

theorem expand (f : (ι → ZMod n) → ℝ) (v : ι → ZMod n) :
    mode f (character v) = mode (column f v) (basic n) := by
  unfold mode Conditioning.transform column
  simp_rw [Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a _
  rw [sum_eq_single (dot v a)]
  · simp [character]
  · intro t _ off
    simp [Ne.symm off]
  · simp

variable {G : Type}

theorem tests (u v : G → (ι → ZMod n) → ℝ) (ε : ℝ)
    (h : ∀ g w t, |column (fun a => u g a - v g a) w t| ≤ ε) :
    Control u v (n * ε) := by
  intro g χ
  obtain ⟨w,rfl⟩ := all χ
  rw [expand]
  unfold mode Conditioning.transform
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _t : ZMod n, ε := by
      apply sum_le_sum
      intro t _
      simpa only [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real,
        Real.norm_eq_abs] using h g w t
    _ = _ := by simp [ZMod.card]

end MRChecks.Scalar
#print axioms MRChecks.Scalar.tests
