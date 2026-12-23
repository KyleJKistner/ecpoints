import MRField.Release.QAInterpSize

/-! A fixed choice of paired test lists and the host rectangle selection
with the literal paired colour. No vertex witness enters the definition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel
variable {k : Type} [Field k] [NumberField k] {p m t l M n d : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (D : Marks k) (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex)

def chosenLists (d : ℕ) : Bool → Fin d → SAV.GK k :=
  if h : ∃ lists : Bool → Fin d → SAV.GK k, Lists D F j ht ref lists then
    h.choose else fun _ _ => 1

/-- A single comparison vertex per sign suffices to certify the choice. -/
theorem chosen_valid
    (control : ∀ b : Bool, ∃ (φ : SAV.GK k →* Indices p t) (hc : IsLocallyConstant φ)
        (σ : Fin l → SAV.GK k),
      OtherTests A (support D F) (fixedAction F j ht ref b) (awayTests D F) φ σ hc ∧
      Nat.card (MRField.killed p (Geom A)) ^ l * p ^ Change.dimension A φ hc ≤ 2^d) :
    Lists D F j ht ref (chosenLists D F j ht ref d) := by
  have H : ∃ lists : Bool → Fin d → SAV.GK k, Lists D F j ht ref lists := by
    apply Classical.axiomOfChoice
    intro b
    obtain ⟨φ,hc,σ,hh,bd⟩ := control b
    exact size_list A _ _ _ φ σ hc hh bd
  rw [chosenLists,dite_eq_left H]
  exact H.choose_spec

def panelPaint (n d : ℕ) := recordPair D F n (chosenLists D F j ht ref d)

theorem selected [NeZero M] (n d : ℕ) {δ : ℝ}
    (he : 0 < ε) (collision : e.NoCollisions M δ)
    (small : (l : ℝ) * δ <
      (ε / (Nat.card (Experiment.Axes.Panel.Color (p^(m+1)) l × Paired A p t n l d) : ℝ)) ^
        (M^l)) :
    Nonempty (F.Rectangle M (panelPaint D F j ht ref n d)) := by
  have := paired_finite A p t n l d
  let : Fintype (Paired A p t n l d) := Fintype.ofFinite _
  apply F.find he collision
  rwa [Nat.card_eq_fintype_card] at small

end QAInterp
#print axioms QAInterp.chosen_valid
#print axioms QAInterp.selected
#print axioms QAInterp.panel_corner
#print axioms QAInterp.rectangle_faces
