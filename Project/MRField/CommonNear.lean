import MRField.AllHistories
import MRField.NearFibre
import MRField.RestoredLaw

/-!
# Testing a single quotient of the common observation

The exceptional set for the analytic estimate may include primes inside
the interval itself. No such prime is removed from the experiment.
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


variable {D : Type} [Group D] [Fintype D] {m : ℕ} [NeZero m]

theorem near_project (a : Avoid L R) (proj : G →* D) (hs : Function.Surjective proj)
    (hd : m ∣ N) (he : ∀ y : D, y^m = 1) {σ : GK L →* D}
    (hp : proj.comp ρ = σ) {δ : ℝ}
    (hl : Near (traceOf σ a : Trials L D m R U i j → _) δ) :
    Near (proj ∘ traceOf ρ a : Trials L G N R U i j → _) δ := by
  subst σ
  exact (hl.pull (shorten_mass proj hs hd)).of_equal fun u =>
    (shorten_read proj hd he a u).symm

variable {Z : Type} [Fintype Z] {Y : Z → Type}
  [∀ z, Group (Y z)] [∀ z, Fintype (Y z)]
  {f : ∀ z, GK L →* Y z} {r₀ : Z → ℕ} [∀ z, NeZero (r₀ z)]
  {I' : Type} [Fintype I'] {t' : I' → FinPlace K} {R' : Finset Nat.Primes}



theorem Shield.all_near (d : Shield s c t R U X i j)
    (hu : 0 < U) (z : Z)
    (hs : Function.Surjective (f z)) (he : ∀ y : Y z, y ^ (r₀ z) = 1)
    (budget : Budget L (r₀ z) U X C i) (ha : Sampling.Ample U (2*C^2) i)
    (hl : IsLocallyConstant (f z)) (hR : R ⊆ R')
    (hQ : Quiet (f z) R') (hg : (Nat.card (Y z) : ℝ) ≤ C^i)
    (hr : (R'.card : ℝ) ≤ C^i) (hc : ∀ r ∈ R', (r.val:ℝ) ≤ max U (2*X)) :
    Near (d.entry f r₀ z) (tolerance L i) :=
  near_project d.avoid (view f z) (view_surjective f z hs) (entry_dvd n r₀ z)
    he (view_eq f z) (budget.restored hu ha d.avoid hR hl hs he hg hQ hr hc j)

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.Shield.all_near
