import MRField.Release.QAInterpWorkingPlaces

/-! Common local tests at every prolongation above the fixed support. -/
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
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (side : Bool)

abbrev fixedSites := {i : QACorner.Point // QACorner.Point.place k i ∈ fixed F}

def fixedRegion (i : fixedSites F) : Set (SAV.GK k) :=
  Set.range (QACorner.Point.map k i.val)

def fixedTwist (_ : fixedSites F) := (comparison F j ht side ref : SAV.GK k → Indices p t)

theorem fixed_everywhere (v : F.Vertex) (i : fixedSites F)
    (g : SAV.GK k) (hg : g ∈ fixedRegion F i) :
    comparison F j ht side v g = fixedTwist F j ht ref side i g := by
  obtain ⟨u,rfl⟩ := hg
  let D := tameMarks k
  obtain ⟨a,ha⟩ := local_factor D i.val
  let r := QACorner.Point.map k i.val u
  have eq (f : SAV.GK k →* Indices p t) : f (a*r*a⁻¹) = f r := by
    rw [map_mul,map_mul,map_inv,mul_comm (f a),mul_assoc,mul_inv_cancel,mul_one]
  have h₀ : comparison F j ht side v (a*r*a⁻¹) = comparison F j ht side ref (a*r*a⁻¹) :=
    signed_eq side _ _ _ (fixed_eq D F v ref ⟨_,i.prop⟩ _ (ha u))
  exact (eq (comparison F j ht side v)).symm.trans (h₀.trans (eq (comparison F j ht side ref)))

theorem local_everywhere (D : Marks k) (good : ∀ w ∉ fixed F, Quiet A p (D.τ w))
    (Y : F.Matrix M) (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (u v : Fin l → Fin M) (S : Finset (Fin l)) :
    LocalData A (matrixGrid F j ht Y) u v side (fixedRegion F)
      (fixedTwist F j ht ref side) (awayTests D F) (atMarks D F Y) S :=
  ⟨fixed_everywhere F j ht ref side (F.corner Y (vertex u v S)),
    (panel_local D F j ht ref side good Y apart u v S).2⟩

end QAInterp
#print axioms QAInterp.fixed_everywhere
#print axioms QAInterp.local_everywhere
