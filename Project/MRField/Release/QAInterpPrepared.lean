import MRField.Release.QAInterpPatch
import MRField.Release.QAInterpOther

/-! One palette chosen before any matrix.  Full and punctured boxes
use the same detecting lists with the prescribed option marks. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation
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
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (side : Bool)
  (E : ByOption F) (Y : F.Matrix M)

def ComparisonBound (d : ℕ) := ∀ side : Bool, ∃ v : F.Vertex,
  Nat.card (MRField.killed p (Geom A)) ^ l *
    p ^ Change.dimension A (comparison F j ht side v) (comparison_lc F j ht side v) ≤ 2^d

abbrev panelLists (d : ℕ) := chosenLists (tameMarks k) F j ht ref d

abbrev optionColor (n d : ℕ) := optionPair F E n (panelLists F j ht ref d)

theorem patch_active (D : Marks k) (ok : NormalOptions F ht E)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (w : Fin l → Fin M) (i : Fin l) :
    Character.rotation (layer_order F j ht (F.corner Y w))
      ((patch D F E Y).τ (F.prime (Y i (w i)))) = generator (p^(t+1)) := by
  rw [patch_tau D F E Y apart]
  exact active_rotation F ht (F.corner Y w) i _ (ok i (Y i (w i)))

theorem prepared (odd : Odd p) (reserve : exceptions A p ⊆ s.S)
    (bound : ComparisonBound F j ht d) (ok : NormalOptions F ht E) :
    (∀ w ∉ fixed F, Quiet A p ((patch (tameMarks k) F E Y).τ w)) ∧
    Lists (patch (tameMarks k) F E Y) F j ht ref (panelLists F j ht ref d) := by
  have rb := (contains_bad A p).trans reserve
  exact ⟨panel_quiet A _ _ rb,
    patch_lists _ F ht E Y j ref rb (reads_on _ F (panel_tame F)) ok
      (ready F j ht ref odd reserve bound).2⟩

theorem option_selected [NeZero M] (n d : ℕ) {δ : ℝ}
    (he : 0 < ε) (collision : e.NoCollisions M δ)
    (small : (l : ℝ) * δ <
      (ε / (Nat.card (Experiment.Axes.Panel.Color (p^(m+1)) l × Paired A p t n l d) : ℝ)) ^
        (M^l)) :
    Nonempty (F.Rectangle M (optionColor F j ht ref E n d)) := by
  have := paired_finite A p t n l d
  let : Fintype (Paired A p t n l d) := Fintype.ofFinite _
  apply F.find he collision
  rwa [Nat.card_eq_fintype_card] at small

def patchedRectangle (D : Marks k) (lists : Bool → Fin d → SAV.GK k)
    (B : F.Rectangle M (optionPair F E n lists)) :
    F.Rectangle M (recordPair (patch D F E B.data) F n lists) where
  data := B.data
  apart := B.apart
  full := B.full
  constant u v := Prod.ext (B.common u v).1
    ((patch_pair D F E B.data B.apart n lists u).trans (((B.common u v).2).trans
      (patch_pair D F E B.data B.apart n lists v).symm))

variable (u v : Fin l → Fin M)

/-- A separated proper-face box with one common preassigned color per face.
Both the test lists and all active inertia elements were fixed in advance. -/
theorem option_corner (odd : Odd p) (reserve : exceptions A p ⊆ s.S)
    (bound : ComparisonBound F j ht d) (ok : NormalOptions F ht E)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (J' : Finset (Fin l)) (out : j ∉ J') (prec : #(insert j J') ≤ n)
    (hit : ∀ S ⊂ insert j J', F.favorable (F.corner Y (vertex u v S)))
    (mono : ∀ H ⊂ insert j J', ∀ S ⊆ H, ∀ T ⊆ H,
      optionColor F j ht ref E n d (F.corner Y (vertex u v S)) =
      optionColor F j ht ref E n d (F.corner Y (vertex u v T)))
    (shift : Trace A p t) :
    let G := matrixGrid F j ht Y
    let sgn := actSign p t side
    let ρ := actionOn A p t
    let π := Coeff.pi p t
    ∃ raw : SAV.GK k → Finset (Fin l) → Trace A p t,
      (∀ g, raw g (insert j J') = 0) ∧
      (∀ g, ∀ H ⊂ insert j J', eval π (raw g) H =
        shifted G u v sgn ρ (values A G u v side) shift H g) ∧
      ∀ g h, ∀ H ⊂ insert j J',
        MRChecks.Action.factor π (slope G u v sgn g) H (j::J'.toList) •
          base G u v sgn ρ ∅ g (eval π (raw h) H) -
          eval π (raw (g*h)) H + eval π (raw g) H ∈
          multiples π (#J'+2) (Trace A p t) := by
  have q := prepared F j ht ref E Y odd reserve bound ok
  refine panel_corner _ F j ht ref side _ Y u v q.1 q.2 apart J' out prec hit ?_ shift
  intro H hH S hS T hT
  rw [patch_pair _ F E Y apart,patch_pair _ F E Y apart]
  exact mono H hH S hS T hT

theorem option_faces (odd : Odd p) (reserve : exceptions A p ⊆ s.S)
    (bound : ComparisonBound F j ht d) (ok : NormalOptions F ht E)
    (B : F.Rectangle M (optionColor F j ht ref E n d)) (prec : l ≤ n)
    (shift : Trace A p t) (baseSet H : Finset (Fin l)) (dis : Disjoint baseSet H) :
    let G := matrixGrid F j ht B.data
    let f := shifted G u v (actSign p t side) (actionOn A p t) (values A G u v side) shift
    ∃ Z : Finset (Fin l) → SAV.GK k → Trace A p t, ∀ S ⊆ H,
      MRChecks.Raw.diff f baseSet S = Coeff.pi p t ^ #S • Z S ∧
      eval (Coeff.pi p t) Z S = f (baseSet ∪ S) := by
  have q := prepared F j ht ref E B.data odd reserve bound ok
  exact rectangle_faces _ F j ht ref side _ u v q.1 q.2 (patchedRectangle F E _ _ B)
    prec shift baseSet H dis

end QAInterp
#print axioms QAInterp.patch_active
#print axioms QAInterp.prepared
#print axioms QAInterp.option_selected
#print axioms QAInterp.patchedRectangle
#print axioms QAInterp.option_corner
#print axioms QAInterp.option_faces
