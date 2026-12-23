import MRField.OtherPlaces
import MRField.Estimate

/-!
# The actual vector of outgoing readings as a finite-group-valued observation
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sites
open Local Prime.PIT Place Primes Finset Ray
variable {K : Type} [Field K] [NumberField K]
  {L : IntermediateField ℚ ℂ} [NumberField L] [Algebra K L] [IsGalois K L]
  {v : FinPlace K} {r : Nat.Primes} {w : FinPlace L}

open Symbols Frobenius CyclicTests Real
open OAI.NumberTheory.RankCircuits.PNT
variable {I : Type} [Fintype I] {m n : ℕ} [NeZero m] [NeZero n]
  {ζ : L} {S : Finset (FinPlace K)} {t : I → FinPlace K} {α : I → Kˣ}
  {R : Finset Nat.Primes} {u z Y δ : ℝ}


open Primes.Cells Euler
variable {A : Type} {c : Atom K m → A} {U : ℝ} {i j : ℕ} {b : A}

variable {X a₀ b₀ : ℝ} {J : ℕ} {P : A → Prop} {T : Finset (Key K m A)}

variable {H W : ℝ} {B x : ℕ}

variable {Ω G : Type} [Fintype Ω] [Fintype G]

def code (n : ℕ) [NeZero n] (a : I → qbar) : GroupOf I n :=
  Function.invFun values a

theorem inj_values : Function.Injective (values (I := I) (n := n)) :=
  fun x y e => funext fun j => Subtype.ext (Units.ext (congrFun e j))

@[simp] theorem code_values (x : GroupOf I n) :
    code n (values x) = x := Function.leftInverse_invFun inj_values x

def observed (n : ℕ) [NeZero n] (α : I → Kˣ) (a : Atom K m) : GroupOf I n :=
  code n (letterValues α a)

theorem actual (a : Atom K m) (ho : orderOf a.2.val.val = n)
    (hu : ∀ d, isUnitAt a.1 (α d)) :
    values (observed n α a) = letterValues α a := by
  refine Function.invFun_eq ⟨?_,?_⟩
  · exact fun d =>
      ⟨a.2.val.val.toUnits ⟨Idele.diag (α d) _,hu d⟩,by
        apply Units.ext
        let x : a.1.place.subgroup := ⟨Idele.diag (α d) _,hu d⟩
        change a.2.val.val x ^ n = 1
        rw [← Char.pow_apply,← ho,pow_orderOf_eq_one,Char.one_apply]⟩
  · funext d
    exact (symbol_of_unit a.2 (hu d)).symm

def aggregate (p : Ω → G) (B : Finset G) (f : G → ℝ) :=
  ∑ u : Ω, gate B f (p u)

theorem aggregate_count (p : Ω → G) (B : Finset G) :
    aggregate p B (fun _ => 1) = (Nat.card {u : Ω // p u ∈ B} : ℝ) := by
  rw [aggregate,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [gate,sum_boole]

/-- Count after conditioning on any nonempty set of readings.
The scale c is the exact geometric multiplicity removed by the sum formula. -/
def Law (p : Ω → G) (Y δ c : ℝ) :=
  ∀ (B : Finset G), B.Nonempty → ∀ (f : G → ℝ), (∀ g, 0 ≤ f g ∧ f g ≤ 1) →
    let N := (Nat.card {u : Ω // p u ∈ B} : ℝ)
    δ * Y * B.card / 2 ≤ log Y * (c * N) ∧ 0 < N ∧
    |aggregate p B f / N - (∑ g ∈ B, f g) / B.card| ≤ 8*δ

variable {s : Key K m A} [Fintype (Word.option (tag c U i) (good S) s)]

def atSlot (n : ℕ) [NeZero n] (α : I → Kˣ)
    (w : Word.option (tag c U i) (good S) s) := observed n α w.val

theorem sampling (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (h : ∀ r ∉ R, Safe S t L n r) (ha : ∀ j, Pole S (t j) (α j))
    (e : Draw K L m n R (log Y) (log ((1+δ)*Y)) ≃ Ω) (p : Ω → GroupOf I n)
    (he : ∀ d, p (e d) = observed n α (atom d))
    (B : Finset (GroupOf I n)) (f : GroupOf I n → ℝ) :
    sample (groupMap hζ (algebraMap K L) α) n (gate B f) R Y δ =
      coefficient K L I n * aggregate p B f := by
  have hf : gate B f = (gate B f ∘ code n) ∘ values := by
    ext x
    simp
  rw [sample,hf,total hζ hn hd h ha,aggregate,← e.sum_comp]
  refine congrArg _ (sum_congr rfl fun d _ => ?_)
  rw [he]
  rfl

end Sites
end MRField
#print axioms MRField.Sites.sampling
#print axioms MRField.Sites.actual
