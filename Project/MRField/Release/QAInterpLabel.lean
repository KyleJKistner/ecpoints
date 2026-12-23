import MRField.Release.QAInterpRelattice

/-! An extra character label and two characterwise cochains. The
preassigned color of a vertex reads only its own options. The same
color becomes the record at the patched marks on every separated
matrix. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)

theorem labeled_bound (I : Type) [Finite I] (p m t n l d : ℕ) [Fact p.Prime] :
    Nat.card (Experiment.Axes.Panel.Color (p^(m+1)) l × (Option I × Paired A p t n l d)) ≤
      (Nat.card I + 1) * colorBound A p m n l d := by
  have := paired_finite A p t n l d
  have h := colors_bound A p m t n l d
  rw [Nat.card_prod] at h
  rw [Nat.card_prod,Nat.card_prod,Finite.card_option,mul_left_comm]
  exact Nat.mul_le_mul_left _ h

variable {A} {p m t l M n d : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (E : ByOption F)
  {I : Type} (label : Character k → Option I)
  (value : Character k → Bool → SAV.GK k → Trace A p t)

def labeledColor (n d : ℕ) (z : F.Vertex) : Option I × Paired A p t n l d :=
  (label (F.χ z), fun b =>
    (fun i => Submodule.Quotient.mk (value (F.χ z) b ((E i (z i)).τ (F.prime (z i)))),
     fun i => Submodule.Quotient.mk (value (F.χ z) b (panelLists F j ht ref d b i))))

local notation "color₀" => labeledColor F j ht ref E label value

theorem labeled_select [Finite I] [NeZero M] (n d : ℕ) {δ : ℝ}
    (he : 0 < ε) (collision : e.NoCollisions M δ)
    (small : (l : ℝ) * δ <
      (ε / (((Nat.card I + 1) * colorBound A p m n l d : ℕ) : ℝ)) ^ (M^l)) :
    Nonempty (F.Rectangle M (color₀ n d)) := by
  have := paired_finite A p t n l d
  let : Fintype (Option I × Paired A p t n l d) := Fintype.ofFinite _
  let W := Experiment.Axes.Panel.Color (p^(m+1)) l × (Option I × Paired A p t n l d)
  have pos : 0 < (Nat.card W : ℝ) := by exact_mod_cast Nat.card_pos
  apply F.find he collision
  rw [← Nat.card_eq_fintype_card]
  apply small.trans_le
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_left he.le pos (by exact_mod_cast labeled_bound A I p m t n l d)

variable (Y : F.Matrix M)

theorem labeled_patch (apart : ∀ i, Function.Injective (F.prime ∘ Y i)) (n d : ℕ)
    (w : Fin l → Fin M) :
    (label (F.χ (F.corner Y w)), fun b =>
      color (Coeff.pi p t) (atMarks (patch (tameMarks k) F E Y) F Y)
        (panelLists F j ht ref d b) n w (value (F.χ (F.corner Y w)) b)) =
      color₀ n d (F.corner Y w) := by
  refine Prod.ext rfl (funext fun b => Prod.ext ?_ rfl)
  funext i
  change Submodule.Quotient.mk
    (value _ b ((patch (tameMarks k) F E Y).τ (F.prime (Y i (w i))))) = _
  rw [patch_tau _ F E Y apart]
  rfl

variable (u v : Fin l → Fin M) (J' : Finset (Fin l))

/-- Only the base needs a point pair for a label to be found. -/
structure LabeledFaces (n d : ℕ) : Prop where
  apart : ∀ i, Function.Injective (F.prime ∘ Y i)
  out : j ∉ J'
  prec : #(insert j J') ≤ n
  origin : F.favorable (F.corner Y (vertex u v ∅))
  mono : ∀ S ⊂ insert j J',
    F.record (labeledColor F j ht ref E label value n d) (F.corner Y (vertex u v S)) =
    F.record (labeledColor F j ht ref E label value n d) (F.corner Y (vertex u v ∅))

theorem labeled_lower (R : F.Rectangle M (color₀ n d))
    (out : j ∉ J') (prec : l ≤ n) :
    LabeledFaces F j ht ref E label value R.data u v J' n d where
  apart := R.apart
  out := out
  prec := le_trans (by simpa using card_le_univ (insert j J')) prec
  origin := R.full _
  mono _ _ := R.constant _ _

end QAInterp
#print axioms QAInterp.labeled_bound
#print axioms QAInterp.labeled_select
#print axioms QAInterp.labeled_patch
#print axioms QAInterp.labeled_lower
