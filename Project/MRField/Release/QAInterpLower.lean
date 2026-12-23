import MRField.Release.QAInterpAdjacent
import MRField.Release.QAInterpAllInertia
import MRField.Release.QAInterpMembership
import MRField.Release.QAInterpPalette

/-! One collection of proper faces gives all polynomial witnesses on
both signs, at all fixed shifts. This file packages the data actually
used by the scaled and unscaled applications. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAInterp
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
  (E : ByOption F) (Y : F.Matrix M)

variable (u v : Fin l → Fin M) (J' : Finset (Fin l))

/-- Only proper vertices, compared with the common base. -/
structure LowerFaces (n d : ℕ) : Prop where
  apart : ∀ i, Function.Injective (F.prime ∘ Y i)
  out : j ∉ J'
  prec : #(insert j J') ≤ n
  hit : ∀ S ⊂ insert j J', F.favorable (F.corner Y (vertex u v S))
  mono : ∀ S ⊂ insert j J',
    F.record (optionColor F j ht ref E n d) (F.corner Y (vertex u v S)) =
    F.record (optionColor F j ht ref E n d) (F.corner Y (vertex u v ∅))

abbrev firstColor (n d : ℕ) :=
  optionColor F j ht ref E n d (F.corner Y (vertex u v ∅))

local notation "G₀" => matrixGrid F j ht Y
local notation "Z" => fun S => F.corner Y (vertex u v S)
local notation "box" => insert j J'

variable {F j ht ref E Y u v J'}

namespace LowerFaces
variable (L : LowerFaces F j ht ref E Y u v J' n d)
include L

theorem same (S : Finset (Fin l)) (hs : S ⊂ box) :
    F.color (Z S) = F.color (Z ∅) := congrArg Prod.fst (L.mono S hs)

theorem colored (H : Finset (Fin l)) (hh : H ⊂ box) :
    ColoredFace F E Y u v (panelLists F j ht ref d) (firstColor F j ht ref E Y u v n d) ∅ H := by
  intro S hs
  rw [empty_union]
  have proper := Finset.ssubset_of_subset_of_ssubset hs hh
  exact ⟨L.hit S proper,congrArg Prod.snd (L.mono S proper)⟩

theorem source (odd : Odd p) (reserve : exceptions A p ⊆ s.S)
    (bound : ComparisonBound F j ht d) (ok : NormalOptions F ht E)
    (shift : Trace A p t) :
    ∃ raw : SAV.GK k → Finset (Fin l) → Trace A p t,
      (∀ g, raw g box = 0) ∧ (∀ g, ∀ H ⊂ box, eval (Coeff.pi p t) (raw g) H =
        panelShift F j ht side Y u v shift H g) := by
  have mono : ∀ H ⊂ box, ∀ S ⊆ H, ∀ T ⊆ H,
      optionColor F j ht ref E n d (Z S) = optionColor F j ht ref E n d (Z T) := by
    intro H hh S hs T ht'
    exact congrArg Prod.snd
      ((L.mono S (Finset.ssubset_of_subset_of_ssubset hs hh)).trans
        (L.mono T (Finset.ssubset_of_subset_of_ssubset ht' hh)).symm)
  obtain ⟨raw,top,read,_⟩ := option_corner F j ht ref side E Y u v odd reserve bound ok
    L.apart J' L.out L.prec L.hit mono shift
  exact ⟨raw,top,read⟩

end LowerFaces

variable {V P : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup P] [Module (Coeff.O p t) P]

/-- A map to a constituent followed by a lattice inclusion. The
projection and action comparisons are data from the lattice construction. -/
structure Transport (A : SAV.AbVar k) (p t : ℕ) [Fact p.Prime]
    (V P : Type) [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup P] [Module (Coeff.O p t) P] where
  f : Trace A p t →ₗ[Coeff.O p t] V
  inc : P →ₗ[Coeff.O p t] V
  reg : regular (Coeff.pi p t) V
  inj : Function.Injective inc
  ambient : SAV.GK k → Module.End (Coeff.O p t) V
  act : SAV.GK k → Module.End (Coeff.O p t) P
  project : ∀ g x, f (actionOn A p t g x) = ambient g (f x)
  stable : ∀ g x, inc (act g x) = ambient g (inc x)

def original (A : SAV.AbVar k) (p t : ℕ) [Fact p.Prime] :
    Transport A p t (Trace A p t) (Trace A p t) where
  f := LinearMap.id
  inc := LinearMap.id
  reg := regular_tate _ _ _
  inj := fun _ _ h => h
  ambient := actionOn A p t
  act := actionOn A p t
  project _ _ := rfl
  stable _ _ := rfl

namespace Transport
variable (L : Transport A p t V P)

omit [NumberField k] in
include L in
theorem regular_sub : regular (Coeff.pi p t) P := Scaled.regular_sub L.inc L.reg L.inj

def twist (a : SAV.GK k → Coeff.O p t) (g : SAV.GK k) := a g • L.act g

end Transport
end QAInterp
#print axioms QAInterp.LowerFaces.same
#print axioms QAInterp.LowerFaces.colored
#print axioms QAInterp.LowerFaces.source
#print axioms QAInterp.original
#print axioms QAInterp.Transport.regular_sub
