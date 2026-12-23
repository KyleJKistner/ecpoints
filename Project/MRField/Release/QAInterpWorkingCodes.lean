import MRField.Release.QAInterpWorkingStamp

/-! Encode the two simultaneous shifts in the same finite set as the
saturated pair. Decoding precedes choice of an integral representative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8600
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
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
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (E : ByOption F) (Y : F.Matrix M)
  (B : WorkingPair A p t) {q : ℕ}

namespace WorkingPair
local notation "π" => Coeff.pi p t

def code (m n q : ℕ) (χ : Character k) (τ : SAV.GK k) : PieceCode B.piece q :=
  fun b => (B.lat b).recode q (truncate q (Submodule.Quotient.mk
    ((B.lat b).value m b χ τ) : Dig π n (↥(B.lat b).space)))

def shift (w : PieceCode B.piece q) (b : Bool) : (B.lat b).space :=
  multiplier p t b • representative (((B.lat b).recode q).symm (w b))

theorem shift_code (m n q : ℕ) (χ : Character k) (τ : SAV.GK k) (b : Bool) :
    B.shift (B.code m n q χ τ) b =
      multiplier p t b • representative (truncate q
        (Submodule.Quotient.mk ((B.lat b).value m b χ τ) : Dig π n (↥(B.lat b).space))) := by
  simp only [shift,code,Equiv.symm_apply_apply]

theorem shifts_finite (q : ℕ) : (Set.range (B.shift (q := q))).Finite := by
  have := pieceCode_finite B.piece q
  exact Set.finite_range _

theorem shifts_bound (q : ℕ) :
    Nat.card (Set.range (B.shift (q := q))) ≤ (Nat.card (MRField.killed p (Geom A)) ^ q)^2 := by
  have := pieceCode_finite B.piece q
  exact (Nat.card_le_card_of_surjective (Set.rangeFactorization (B.shift (q := q)))
    Set.rangeFactorization_surjective).trans (pieceCode_bound B.piece q)

theorem stamp_code {χ ξ : Character k} {θ η : Fin l → SAV.GK k}
    (eq : B.stamp F j ht ref n d χ θ = B.stamp F j ht ref n d ξ η) (q : ℕ) (i : Fin l) :
    B.code m n q χ (θ i) = B.code m n q ξ (η i) := by
  funext b
  exact congrArg ((B.lat b).recode q) (congrArg (truncate q)
    (((B.lat b).encode n).injective (congrFun (congrArg Prod.fst (congrFun eq b)) i)))

def direction (n q : ℕ) (z : F.Vertex) (i : Fin l) : PieceCode B.piece q :=
  B.code m n q (F.χ z) ((E i (z i)).τ (F.prime (z i)))

theorem paint_code {z z' : F.Vertex}
    (eq : B.paint F j ht ref E n d z = B.paint F j ht ref E n d z') (q : ℕ) (i : Fin l) :
    B.direction F E n q z i = B.direction F E n q z' i := by
  rw [B.paint_stamp,B.paint_stamp] at eq
  exact B.stamp_code F j ht ref eq q i

variable {F j ht ref E Y B} {u v : Fin l → Fin M} {J' : Finset (Fin l)}

theorem Box.codes (R : B.Box F j ht ref E Y n d) (u v : Fin l → Fin M) (q : ℕ) :
    B.direction F E n q (F.corner Y u) = B.direction F E n q (F.corner Y v) :=
  funext fun i => B.paint_code F j ht ref E (congrArg Prod.snd (R.same u v)) q i

theorem Punctured.codes (R : B.Punctured F j ht ref E Y u v J' n d)
    (S : Finset (Fin l)) (hs : S ⊂ insert j J') (q : ℕ) :
    B.direction F E n q (F.corner Y (vertex u v S)) =
    B.direction F E n q (F.corner Y (vertex u v ∅)) :=
  funext fun i => B.paint_code F j ht ref E (congrArg Prod.snd (R.same S hs)) q i

end WorkingPair
end QAInterp
#print axioms QAInterp.WorkingPair.shift_code
#print axioms QAInterp.WorkingPair.shifts_finite
#print axioms QAInterp.WorkingPair.shifts_bound
#print axioms QAInterp.WorkingPair.stamp_code
#print axioms QAInterp.WorkingPair.paint_code
#print axioms QAInterp.WorkingPair.Box.codes
#print axioms QAInterp.WorkingPair.Punctured.codes
