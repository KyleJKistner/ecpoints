import MRField.Release.QACornerExtension
import MRField.Release.QACornerAverage

/-!
# Exactly the host cochain subgroup

For a cochain in a finite kernel, the lower membership and the upper
lifting requirements follow from a single condition at each selected
finite place. All extensions and all infinite places are accounted for.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2650000
set_option maxRecDepth 8000
namespace QACorner.Kummer
open MRField MRField.Orbit MRField.Arch MRScout.Selected SAV
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    (A : AbVar k) {p t : ℕ} [Fact p.Prime]
    (φ : GK K →* Indices p t) (hc : IsLocallyConstant φ)
    (a b : Point)
local notation "D" => Change.D A p t K
local notation "α" => Change.model A φ hc
local notation "places" => Point.places K a b

theorem allowed_iff (odd : 2 < p) {x : GK K → Change.fibre A p t K}
    {n : ℕ} (kill : ∀ g, (D^n) (x g) = 0) :
    x ∈ Change.allowed A φ hc ↔ (α).crossed x ∧
      ∀ i ∈ places, x ∘ Point.map K i ∈ (rule A φ hc i).test := by
  refine ⟨fun h => ⟨h.1,fun i _ => of_allowed A φ hc i h⟩,?_⟩
  rintro ⟨hx,h⟩
  let := scalars k K
  refine all_lifts A φ hc (copyLift k K) copy_bijective hx ?_
  intro v
  cases v with
  | infinite v => exact small_group A φ hc odd _ (arch_order v) hx kill
  | finite v => exact finite_places A φ hc a b hx h v

variable {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U]
    (q : Readings (Coeff.pi p t) U (Change.D A p t K))

def space (odd : 2 < p) (complete : q.Complete) (n m : ℕ) :
    q.Space α (fun i : ↥places => (Point.map K i.val : Point.group K i.val → GK K))
      (fun i => conditions A φ hc q i.val) n m where
  allowed := Change.allowed A φ hc
  E := Change.parameter A φ hc
  pointwise _ _ := rfl
  enter := by
    intro x hx kill hs
    apply (allowed_iff A φ hc a b odd kill).mpr
    refine ⟨hx,fun i hi => ?_⟩
    obtain ⟨u,hu,eq⟩ := hs ⟨i,hi⟩
    rw [show x ∘ Point.map K i = q.value n ∘ u from funext eq]
    exact hu n
  crossed _ h := h.1
  finite x hx kill i := q.finite (rule A φ hc i.val) complete (of_allowed A φ hc i.val hx)
    (fun g => kill (Point.map K i.val g))

end QACorner.Kummer
#print axioms QACorner.Kummer.allowed_iff
#print axioms QACorner.Kummer.space
