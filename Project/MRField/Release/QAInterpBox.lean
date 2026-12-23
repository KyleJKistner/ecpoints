import MRField.Release.QAInterpPanel

/-! Uniform finite coloring and punctured interpolation on genuine panels.
The common list uses only the fixed panel, before choosing a matrix. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
  {r : e.Axes l} (D : Marks k) (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (side : Bool)

def fixedAction (_w : ↥(fixed F)) :=
  (signed side (F.χ ref) (layer_order F j ht ref) : SAV.GK k → Indices p t)

def atMarks (Y : F.Matrix M) (i : Fin l) (a : Fin M) := D.τ (F.prime (Y i a))

def paint (side : Bool) (n : ℕ) (list : Fin d → SAV.GK k) (z : F.Vertex) :
    Palette A p t n l d :=
  (fun i => Submodule.Quotient.mk (point A p t m side (F.χ z) (D.τ (F.prime (z i)))),
   fun i => Submodule.Quotient.mk (point A p t m side (F.χ z) (list i)))

theorem panel_local (good : ∀ w ∉ fixed F, Quiet A p (D.τ w))
    (Y : F.Matrix M) (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (u v : Fin l → Fin M) (S : Finset (Fin l)) :
    LocalData A (matrixGrid F j ht Y) u v side (support D F)
      (fixedAction F j ht ref side) (awayTests D F) (atMarks D F Y) S := by
  let w := vertex u v S
  let z := F.corner Y w
  refine ⟨fun i g hg => signed_eq side (layer_order F j ht z) (layer_order F j ht ref) g
    (fixed_eq D F z ref i g hg),?_,?_⟩
  · rintro g ⟨⟨q,hq,rfl⟩,ha⟩
    refine ⟨good q hq,signed_one side (layer_order F j ht z) _ (unramified D _ _ ?_)⟩
    apply outside_ram F z q hq
    intro i he
    exact ha ⟨(i,w i),congrArg D.τ he⟩
  intro i a hia
  have ho := prime_out F (Y i a)
  refine ⟨good _ ho,signed_one side (layer_order F j ht z) _ (unramified D _ _ ?_)⟩
  apply outside_ram F z _ ho
  intro i' he
  by_cases eq : i' = i
  · subst i'
    exact hia (apart i he)
  exact F.distinct _ _ eq he

abbrev panelPool :=
  pool A (support D F) (fixedAction F j ht ref side) (awayTests D F)

abbrev Paired (A : SAV.AbVar k) (p t n l d : ℕ) [Fact p.Prime] :=
  Bool → Palette A p t n l d

theorem paired_finite (A : SAV.AbVar k) (p t n l d : ℕ) [Fact p.Prime] :
    Finite (Paired A p t n l d) := by
  have := palette_finite A p t n l d
  infer_instance

def recordPair (n : ℕ) (lists : Bool → Fin d → SAV.GK k) (z : F.Vertex) :
    Paired A p t n l d := fun b => paint D F b n (lists b) z

def Lists (lists : Bool → Fin d → SAV.GK k) :=
  ∀ b, Detects (Coeff.pi p t) (actionOn A p t)
    (conditions A (support D F) (fixedAction F j ht ref b)) (awayTests D F) (lists b)

/-- Only the common space size enters the choice. One list per side. -/
theorem lists_exist (fin : ∀ b, Finite (panelPool D F j ht ref b))
    (size : ∀ b, Nat.card (panelPool D F j ht ref b) ≤ 2^d) :
    ∃ lists : Bool → Fin d → SAV.GK k, Lists D F j ht ref lists := by
  apply Classical.axiomOfChoice
  intro b
  have hf := fin b
  unfold panelPool pool at hf
  exact choose_list _ _ _ _ (size b)

variable (lists : Bool → Fin d → SAV.GK k) (Y : F.Matrix M) (u v : Fin l → Fin M)

/-- The record only sees the selected option in each direction. -/
theorem panel_mono (H : Finset (Fin l))
    (hc : ∀ S ⊆ H, ∀ T ⊆ H,
      recordPair D F n lists (F.corner Y (vertex u v S)) =
      recordPair D F n lists (F.corner Y (vertex u v T))) :
    Mono (Coeff.pi p t) (atMarks D F Y) (lists side) u v H
      (values A (matrixGrid F j ht Y) u v side) n :=
  fun S hs T ht => congrFun (hc S hs T ht) side

/-- A single polynomial with the exact proper equations for each side,
from only lower-facet data on a matrix of genuine panel options. -/
theorem panel_corner (good : ∀ w ∉ fixed F, Quiet A p (D.τ w))
    (detect : Lists D F j ht ref lists)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (J' : Finset (Fin l)) (out : j ∉ J') (prec : #(insert j J') ≤ n)
    (hit : ∀ S ⊂ insert j J', F.favorable (F.corner Y (vertex u v S)))
    (mono : ∀ H ⊂ insert j J', ∀ S ⊆ H, ∀ T ⊆ H,
      recordPair D F n lists (F.corner Y (vertex u v S)) =
      recordPair D F n lists (F.corner Y (vertex u v T)))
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
          multiples π (#J'+2) (Trace A p t) :=
  actual_corner A (matrixGrid F j ht Y) u v side (support D F) (fixedAction F j ht ref side)
    (awayTests D F) (atMarks D F Y) (lists side) j J' out (detect side) prec
    (fun H hH => panel_mono D F j ht side lists Y u v H (mono H hH))
    (fun S hs => ((F.favorable_iff _).mp (hit S hs)).2)
    (fun S _ => panel_local D F j ht ref side good Y apart u v S) shift

/-- On a complete monochromatic Rectangle the host supplies both
favorable points and equality of our records without extra hypotheses. -/
theorem rectangle_faces (good : ∀ w ∉ fixed F, Quiet A p (D.τ w))
    (detect : Lists D F j ht ref lists)
    (B : F.Rectangle M (recordPair D F n lists)) (prec : l ≤ n)
    (shift : Trace A p t) (baseSet H : Finset (Fin l)) (dis : Disjoint baseSet H) :
    let G := matrixGrid F j ht B.data
    let f := shifted G u v (actSign p t side) (actionOn A p t) (values A G u v side) shift
    ∃ Y : Finset (Fin l) → SAV.GK k → Trace A p t, ∀ S ⊆ H,
      MRChecks.Raw.diff f baseSet S = Coeff.pi p t ^ #S • Y S ∧
      eval (Coeff.pi p t) Y S = f (baseSet ∪ S) := by
  let G := matrixGrid F j ht B.data
  have hc := panel_mono D F j ht side lists B.data u v (n := n) univ
    (fun S _ T _ => (B.common (vertex u v S) (vertex u v T)).2)
  exact face_poly G u v (actSign p t side) (actionOn A p t) _ _ _ _ univ _
    (regular_tate _ _ _) (detect side) (by simpa using prec) hc
    (fun S _ => actual_good A G u v side _ _ _ _ S (B.hit (vertex u v S)).2
      (panel_local D F j ht ref side good B.data B.apart u v S)) shift
    baseSet H (subset_univ _) dis

end QAInterp
#print axioms QAInterp.panel_local
#print axioms QAInterp.lists_exist
#print axioms QAInterp.paired_finite
#print axioms QAInterp.panel_mono
#print axioms QAInterp.panel_corner
#print axioms QAInterp.rectangle_faces
