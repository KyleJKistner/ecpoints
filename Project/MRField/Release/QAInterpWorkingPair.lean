import MRField.Release.QAInterpWorkingDigits
import MRField.Release.QAInterpWorkingTable

/-! Two chosen stable lattices. Their characterwise readings have one
uniform palette even when the indices depend on the label. -/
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
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (E : ByOption F)

structure WorkingPair (A : SAV.AbVar k) (p t : ℕ) [Fact p.Prime] where
  piece : Bool → QADuality.Piece A p t
  lat : ∀ b, Working (piece b)

namespace WorkingPair
variable (B : WorkingPair A p t)
local notation "π" => Coeff.pi p t

def Small (m d : ℕ) (χ : Character k) : Prop :=
  ∃ o : orderOf (submark p (m+1) t χ) = p^(t+1),
    ∀ b, ∃ S : Set QACorner.Point,
      let μ := (B.lat b).parameter (signed b χ o) (signed_lc b χ o) S
      Finite (level μ 1) ∧ Nat.card (level μ 1) ≤ 2^d

def Usable (m d : ℕ) (χ : Character k) : Prop :=
  (∀ b, (B.piece b).Active m b χ) ∧ B.Small m d χ

theorem small_dim {χ : Character k}
    (o : orderOf (submark p (m+1) t χ) = p^(t+1))
    (h : ∀ b, ∃ S : Set QACorner.Point,
      let μ := (B.lat b).parameter (signed b χ o) (signed_lc b χ o) S
      Finite (level μ 1) ∧ Nat.card (level μ 1) ≤ p^d) :
    B.Small m (p*d) χ := by
  refine ⟨o,fun b => ?_⟩
  have le : p^d ≤ 2^(p*d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le d
  exact ⟨(h b).choose,(h b).choose_spec.1,le_trans (h b).choose_spec.2 le⟩

theorem size (z : F.Vertex) (hz : B.Small m d (F.χ z)) (b : Bool) :
    (B.lat b).Size F j ht b d := by
  obtain ⟨_,h⟩ := hz
  exact ⟨z,h b⟩

def paint (n d : ℕ) (z : F.Vertex) : Paired A p t n l (l+d) := fun b =>
  let L := B.lat b
  let x := L.value m b (F.χ z)
  (fun i => L.encode n (Submodule.Quotient.mk (x ((E i (z i)).τ (F.prime (z i))))),
   fun i => L.encode n (Submodule.Quotient.mk (x (L.list F j ht ref b d i))))

variable (Y : F.Matrix M)
local notation "τ" => atMarks (patch (tameMarks k) F E Y) F Y
local notation "χ₀" => fun w => F.χ (F.corner Y w)

theorem decode (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    {u v : Fin l → Fin M}
    (h : B.paint F j ht ref E n d (F.corner Y u) = B.paint F j ht ref E n d (F.corner Y v))
    (b : Bool) :
    let L := B.lat b
    color π τ (L.list F j ht ref b d) n u (L.value m b (χ₀ u)) =
    color π τ (L.list F j ht ref b d) n v (L.value m b (χ₀ v)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have e (w : Fin l → Fin M) : τ i (w i) = (E i (Y i (w i))).τ (F.prime (Y i (w i))) :=
      patch_tau _ F E Y apart i (w i)
    simp only [color, e]
    exact ((B.lat b).encode n).injective (congrFun (congrArg Prod.fst (congrFun h b)) i)
  exact ((B.lat b).encode n).injective (congrFun (congrArg Prod.snd (congrFun h b)) i)

end WorkingPair
end QAInterp
#print axioms QAInterp.WorkingPair.small_dim
#print axioms QAInterp.WorkingPair.size
#print axioms QAInterp.WorkingPair.decode
