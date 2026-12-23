import MRField.Release.QACornerCompletion
import MRField.PadComparison
import MRField.PadGood
import MRField.PadExtension
import MRField.InertiaDivision

/-!
# Good inertia on the selected completion

The witness for a local test can be a point over the closure of the
completion. Transport the good-inertia assertion to that field through
the very same embedding used in the finite-cup comparison.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8300
namespace QACorner.Good
open MRField MRField.Arch MRField.Ambient SAV SAV.Descent MRScout MRScout.Selected
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (A : AbVar K)
    {r : Nat.Primes} (e : Pad r) (i : qbar →+* Local.Qpbar r.val)
    (h : Matches e i)
local notation "J" => number K
local notation "E" => SAV.Place.Completion (PlaceMap.place J i)
local notation "H" => Local.localGal J i
local notation "τ" => PlaceMap.pull J i
local notation "t" => PlaceMap.top J i

def sound (p : ℕ) (r : Nat.Primes) : Prop :=
  letI := baseAlgebra K
  (action A (embedding K)).InertiaGood r ∧ ¬ r.val ∣ p

theorem inclusion_move (g : Local.GQp r.val) (x : Local.Qpbar r.val) :
    inclusion e (g x) = move e g (inclusion e x) := by
  apply e.injective
  rw [move_eq]
  change e (e.symm (algebraMap _ _ (g x))) =
    (cp_move g).choose (e (e.symm (algebraMap _ _ x)))
  rw [e.apply_symm_apply,e.apply_symm_apply,(cp_move g).choose_spec]

def atClosure (K : Type) [Field K] [NumberField K] (h : Matches e i) :
    letI := baseAlgebra K
    letI := scalars K K
    AlgebraicClosure (SAV.Place.Completion (PlaceMap.place (number K) i)) →ₐ[K] ℂ := by
  letI := baseAlgebra K
  letI := scalars K K
  let L := SAV.Place.Completion (PlaceMap.place (number K) i)
  refine { (inclusion e).comp (PlaceMap.top (number K) i) with commutes' := ?_ }
  intro x
  rw [IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
  change inclusion e (PlaceMap.top (number K) i
    (algebraMap L _ (algebraMap (number K) L (into K x)))) = _
  rw [PlaceMap.top_spec,PlaceMap.base_spec,into_spec]
  change e.symm (algebraMap _ _ (i (iso K (algebraMap K _ x)))) = _
  rw [← h,e.symm_apply_apply]
  rfl

def localGood (p : ℕ) : Prop :=
  letI := scalars K K
  ∀ g : H, g.val ∈ Local.inertia r.val →
    ∀ (x : A.Point (AlgebraicClosure E)) (n : ℕ),
    (p^n) • ((pointAction A E).act (τ g) x - x) = 0 → (pointAction A E).act (τ g) x = x

theorem selected {p : ℕ} (ok : sound A p r) : localGood A i p := by
  let := baseAlgebra K
  let := scalars K K
  obtain ⟨e,he⟩ := exists_match i
  let j := atClosure e i K he
  have hj : image j ≤ padAlg e := by
    rintro _ ⟨x,rfl⟩
    exact inclusion_mem e (t x)
  intro g hg
  have lift (x) : j ((τ g) x) = move e g.val (j x) := by
    change inclusion e (t ((τ g) x)) = move e g.val (inclusion e (t x))
    rw [PlaceMap.pull_spec,inclusion_move]
  have fix : Fixes (move e g.val) (ground j) := by
    rintro _ ⟨x,rfl⟩
    change move e g.val (j (algebraMap E _ x)) = _
    rw [← lift,AlgEquiv.commutes]
    rfl
  let a := overBase e _ (realized e i K he g)
  let u : fixer (ground j) := ⟨move e g.val,fix⟩
  have res : cut j u = τ g := by
    apply AlgEquiv.ext
    intro x
    exact j.injective ((cut_apply j u x).trans (lift x).symm)
  intro x n hx
  rw [← res] at hx ⊢
  exact transfer (embedding K) e A ok.1 ok.2 j hj a u rfl (move_inertia e _ hg) x n hx

theorem eventually_sound (p : ℕ) [hp : Fact p.Prime] :
    ∀ᶠ r : Nat.Primes in Filter.cofinite, sound A p r := by
  let := baseAlgebra K
  have finite : {r : Nat.Primes | r.val ∣ p}.Finite :=
    (Set.finite_Iic p).preimage (f := fun r : Nat.Primes => r.val)
      Subtype.val_injective.injOn |>.subset fun _ h => Nat.le_of_dvd hp.out.pos h
  have tame : ∀ᶠ r : Nat.Primes in Filter.cofinite, ¬ r.val ∣ p :=
    Filter.eventually_cofinite.mpr (by simpa only [not_not] using finite)
  exact (Ambient.good A (embedding K)).and tame

end QACorner.Good
#print axioms QACorner.Good.inclusion_move
#print axioms QACorner.Good.selected
#print axioms QACorner.Good.eventually_sound
