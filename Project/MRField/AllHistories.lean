import MRField.CommonTrial

/-!
# A finite family of tests, with one marked prime and one prolongation

All statements for a particular index use only its own size bound.
The same sample space and the same marked prime work for every
index of the family. Both the set of excluded primes and the list of
old places may vary with the index.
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

variable {Z : Type} [Fintype Z] {Y : Z → Type}
  [∀ z, Group (Y z)] [∀ z, Fintype (Y z)]
  {f : ∀ z, GK L →* Y z} {r₀ : Z → ℕ} [∀ z, NeZero (r₀ z)]
  {I' : Type} [Fintype I'] {t' : I' → FinPlace K} {R' : Finset Nat.Primes}


abbrev AllTrials (f : ∀ z, GK L →* Y z) (n : ℕ) (r₀ : Z → ℕ)
    (R : Finset Nat.Primes) (U : ℝ) (i j : ℕ) :=
  Trials L (Simultaneous f) (commonPower n r₀) R U i j

def Shield.entry (d : Shield s c t R U X i j) (f : ∀ z, GK L →* Y z)
    (r₀ : Z → ℕ) (z : Z) (u : AllTrials f n r₀ R U i j) :=
  view f z (traceOf (MonoidHom.pi f).rangeRestrict d.avoid u)

omit [∀ z, Fintype (Y z)] [∀ z, NeZero (r₀ z)] in
theorem Shield.same_option (d : Shield s c t R U X i j) (d' : Shield s c t' R' U X i j)
    (hn : 1 < n) (hu : 0 < U) (z : Z) (hd : n ∣ r₀ z)
    (u : AllTrials f n r₀ R U i j) :
    d'.take hn hu hd (d.project d' hn hu (view f z) (entry_dvd n r₀ z) u) =
    d.take hn hu (common_dvd n r₀) u :=
  d.project_mark d' hn hu (view f z) (entry_dvd n r₀ z) hd u

theorem Shield.all_law (d : Shield s c t R U X i j) (d' : Shield s c t' R' U X i j)
    (hn : 1 < n) (hu : 0 < U) (z : Z)
    (hs : Function.Surjective (f z)) (he : ∀ y : Y z, y ^ (r₀ z) = 1)
    (budget : Budget L (r₀ z) U X C i) (hl : IsLocallyConstant (f z))
    (hQ : Quiet (f z) R') (hg : (Nat.card (Y z) : ℝ) ≤ C^i)
    (hr : (R'.card : ℝ) ≤ C^i) :
    Law (d.entry f r₀ z) (endpt U i j) (width i)
      (rate (r₀ z) / ratio (Simultaneous f) (Y z) (commonPower n r₀) (r₀ z)) :=
  d.project_law d' hn hu (view f z) (view_surjective f z hs)
    (entry_dvd n r₀ z) he (view_eq f z)
    (budget.apply hl hs he hg d'.avoid hQ hr d'.cap j)

omit [∀ z, Fintype (Y z)] in
theorem Shield.all_read (d : Shield s c t R U X i j) (d' : Shield s c t' R' U X i j)
    (hn : 1 < n) (hu : 0 < U) (z : Z) (hd : n ∣ r₀ z)
    (he : ∀ y : Y z, y ^ (r₀ z) = 1) (proj : Y z →* GroupOf I' n)
    {α' : I' → Kˣ} (hp : proj.comp (f z) = groupMap s.primitive (inc h) α')
    (ha : ∀ j, Pole s.S (t' j) (α' j))
    (u : AllTrials f n r₀ R U i j) :
    atSlot n α' (d.take hn hu (common_dvd n r₀) u) = proj (d.entry f r₀ z u) := by
  rw [← d.same_option d' hn hu z hd]
  rw [d'.reading hn hu hd ha proj hp]
  have hv := d.project_read (ρ := (MonoidHom.pi f).rangeRestrict) d' hn hu
    (view f z) (entry_dvd n r₀ z) he u
  rw [view_eq] at hv
  exact congrArg proj hv.symm

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.Shield.all_law
#print axioms MRField.Auxiliary.Shield.all_read
