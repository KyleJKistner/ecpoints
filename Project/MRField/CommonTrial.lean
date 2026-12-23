import MRField.RebaseTrial
import MRField.LawPull

/-!
# One generator per option across arbitrary finite histories

The large group and exponent need no analytic bounds. Only the
smaller history on which a given test depends must obey its budget.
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

variable {s} {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {R : Finset Nat.Primes} {C : ℝ} {ρ : GK L →* G}

variable {I' : Type} [Fintype I'] {t' : I' → FinPlace K} {R' : Finset Nat.Primes}
  {D : Type} [Group D] [Fintype D] {m : ℕ} [NeZero m]


theorem Shield.project_law (d : Shield s c t R U X i j) (d' : Shield s c t' R' U X i j)
    (hn : 1 < n) (hu : 0 < U) (proj : G →* D) (hs : Function.Surjective proj)
    (hd : m ∣ N) (he : ∀ y : D, y^m = 1) {k : ℝ} {σ : GK L →* D}
    (hp : proj.comp ρ = σ)
    (hl : Law (traceOf σ d'.avoid : Trials L D m R' U i j → _) (endpt U i j) (width i) k) :
    Law (proj ∘ traceOf ρ d.avoid : Trials L G N R U i j → _) (endpt U i j) (width i)
      (k / ratio G D N m) := by
  subst σ
  exact (hl.pull (d.project_mass d' hn hu proj hs hd)).of_equal fun u =>
    (d.project_read d' hn hu proj hd he u).symm

section Family
variable {Z : Type} [Fintype Z]
  {Y : Z → Type} [∀ z, Group (Y z)] [∀ z, Fintype (Y z)]

/-- The finite image of all the observations in a bounded experiment. -/
abbrev Simultaneous (q : ∀ z : Z, GK L →* Y z) :=
  ↥(MonoidHom.pi q).range

def view (q : ∀ z : Z, GK L →* Y z) (z : Z) :
    Simultaneous q →* Y z where
  toFun g := g.val z
  map_mul' _ _ := rfl
  map_one' := rfl

omit [NumberField L] [Fintype Z] [∀ z, Fintype (Y z)] in
theorem view_surjective (q : ∀ z : Z, GK L →* Y z) (z : Z)
    (hs : Function.Surjective (q z)) : Function.Surjective (view q z) := by
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨(MonoidHom.pi q).rangeRestrict x,rfl⟩

omit [NumberField L] [Fintype Z] [∀ z, Fintype (Y z)] in
theorem view_eq (q : ∀ z : Z, GK L →* Y z) (z : Z) :
    (view q z).comp (MonoidHom.pi q).rangeRestrict = q z := rfl

def commonPower (n : ℕ) (r : Z → ℕ) := n * ∏ z, r z

theorem common_dvd (n : ℕ) (r : Z → ℕ) : n ∣ commonPower n r :=
  dvd_mul_right _ _

theorem entry_dvd (n : ℕ) (r : Z → ℕ) (z : Z) : r z ∣ commonPower n r :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ z)) _

instance common_ne (n : ℕ) [NeZero n] (r : Z → ℕ) [∀ z, NeZero (r z)] :
    NeZero (commonPower n r) :=
  ⟨mul_ne_zero (NeZero.ne _) (Finset.prod_ne_zero_iff.mpr (fun z _ => NeZero.ne (r z)))⟩

end Family
end Auxiliary
end MRField
#print axioms MRField.Auxiliary.Shield.project_law
