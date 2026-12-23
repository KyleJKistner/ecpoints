import MRField.Release.QACornerKummer
import MRField.Release.QACornerCompletion
import MRField.Release.QACornerPull
import MRField.Release.QACornerPlaces
import MRField.Release.QACornerAllowed

/-!
# The Kummer test on the selected local group

The rule at a prolongation agrees in both directions with Change.test
on the chosen lift. Its integral condition is saturated and surjects
onto every finite level of the restricted test.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7600
namespace QACorner.Kummer
open MRField MRField.Arch MRField.Orbit MRScout MRScout.Selected
open OAI.NumberTheory.Transcendence Arith Arith.Local
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] (A : SAV.AbVar k) {p t : ℕ} [Fact p.Prime]
    (φ : SAV.GK K →* Indices p t) (hc : IsLocallyConstant φ)
    (i : Point)
local notation "J" => number K
local notation "w" => completion k K (Sigma.snd i)
local notation "π" => Coeff.pi p t
local notation "D" => Change.D A p t K
local notation "τ" => Point.map K i

abbrev rule : LocalRule D (Point.group K i) :=
  letI := scalars k K
  (data A w φ hc (PlaceMap.pull J i.2)).rule

theorem selected (x : SAV.GK K → Change.fibre A p t K) :
    x ∘ τ ∈ (rule A φ hc i).test ↔
      (letI := scalars k K; x ∈ Change.test A φ hc w) := by
  let := scalars k K
  have e : x ∘ τ = x ∘ ((w).res.comp (PlaceMap.pull J i.2)) :=
    funext fun g => congrArg x (completion_res k K i.2 g).symm
  rw [e]
  exact ⟨extend A w φ hc _ (pull_surjective J i.2),restrict A w φ hc _⟩

theorem of_allowed {x : SAV.GK K → Change.fibre A p t K}
    (h : x ∈ Change.allowed A φ hc) : x ∘ τ ∈ (rule A φ hc i).test := by
  let := scalars k K
  exact (selected A φ hc i x).mpr
    (h.2 J (compatible k K i.2).choose (PlaceMap.place J i.2))

variable {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U]
  (q : Readings (Coeff.pi p t) U (Change.D A p t K))

def conditions : Point.Conditions K (Coeff.O p t) U := fun j => q.condition (rule A φ hc j)

theorem cut_iff (complete : q.Complete) {x : SAV.GK K → Change.fibre A p t K}
    (n : ℕ) (kill : ∀ g, (D^n) (x g) = 0) :
    (∃ u ∈ conditions A φ hc q i, ∀ g, x (τ g) = q.value n (u g)) ↔
      (letI := scalars k K; x ∈ Change.test A φ hc w) := by
  rw [← selected]
  constructor
  · rintro ⟨u,hu,eq⟩
    rw [show x ∘ τ = q.value n ∘ u from funext eq]
    exact hu n
  exact fun h => q.finite _ complete h (fun g => kill (τ g))

end QACorner.Kummer
#print axioms QACorner.Kummer.selected
#print axioms QACorner.Kummer.of_allowed
#print axioms QACorner.Kummer.cut_iff
