import MRField.Release.QAProbeChanged
import MRField.Release.QAProbeRelative

/-! The point cochain is chosen in the initial working lattice.
After a common homothety, the two lattices are compared by inclusion
in the saturated constituent. The column uses the original choice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

open Panel
local notation "G₀" => GK (Arch.number k)

open MRChecks.Power MRChecks.Raw
open MRField.Orbit MRScout.Tower
attribute [local instance 5000] pieceAdd pieceModule

variable {R : Type} [AddCommGroup R] (L : QAProbe.Native.Working A p t R)
local notation "π" => Coeff.pi p t

structure Transport where
  start : QAInterp.Working L.P
  shift : start.space
  offset : ℕ
  depth : ℕ
  inside : ∀ z : start.space, (Coeff.pi p t)^depth • ((Coeff.pi p t)^offset • z.val) ∈
    LinearMap.range L.inc

namespace Transport
variable {L} (B : Transport L)

def embed : ↥B.start.space →ₗ[Coeff.O p t] ↥L.P.lattice :=
  π^B.offset • B.start.space.subtype

omit [NumberField k] in
theorem equiv (g : SAV.GK k) (y : B.start.space) :
    B.embed (B.start.rep g y) = L.P.representation g (B.embed y) :=
  (map_smul (L.P.representation g) (π^B.offset) y.val).symm

omit [NumberField k] in
theorem inj : Function.Injective B.embed :=
  fun _ _ h => Subtype.ext (L.P.regular B.offset h)

omit [NumberField k] in
theorem inside_at {q : ℕ} (le : B.depth ≤ q) (z : B.start.space) :
    π^q • B.embed z ∈ LinearMap.range L.inc :=
  Relative.raise B.embed L.inc B.inside le z

variable (F : r.Panel e.event) (j : Fin l) (ht : t ≤ m) (side : Bool)

def column : Column F L.P.lattice L.U R :=
  { L.column F j ht side with
    val := fun z g => π • B.embed (B.start.value m side (F.χ z) g) -
      scalar p t (signed side (F.χ z) (layer_order F j ht z) g)⁻¹ •
        L.P.representation g (B.embed B.shift) + B.embed B.shift }

variable {M n : ℕ} (E : ByOption F) (Y : F.Matrix M)
    (u v : Fin l → Fin M) (J' : Finset (Fin l))
local notation "G" => matrixGrid F j ht Y
local notation "D" => insert j J'
local notation "u₀" => F.corner Y u
local notation "v₀" => F.corner Y v
local notation "C₀" => B.column F j ht side
local notation "X" => fun H g => B.embed (B.start.values side G u v H g)

theorem grid_raw (I : Finset (Fin l)) :
    (C₀).raw u₀ v₀ I = diff (shifted G u v (actSign p t side)
      L.P.representation X (B.embed B.shift)) ∅ I := by
  unfold Column.raw
  apply congrArg (fun f => diff f ∅ I)
  funext S g
  rw [grid_face]
  rfl

abbrev pushed (T : B.start.Table F j ht E Y u v J' side B.shift n) :=
  T.cut.push B.embed L.P.representation L.P.regular B.equiv

structure Realization (n : ℕ) where
  T : B.start.Table F j ht E Y u v J' side B.shift n
  Z : QACorner.Facets (Coeff.pi p t) j J' (SAV.GK k) L.U
  realization : (B.pushed F j ht side E Y u v J' T).Realizes L.inc L.ρ L.h Z

theorem of_fit (T : B.start.Table F j ht E Y u v J' side B.shift n)
    (fit : ∀ I ⊂ D, (C₀).Fits u₀ v₀ I) :
    Nonempty (B.Realization F j ht side E Y u v J' n) := by
  suffices hh : Scaled.Fits π L.h LinearMap.id L.inc
      (shifted G u v (actSign p t side) L.P.representation X (B.embed B.shift)) D by
    obtain ⟨Z,rz⟩ := (B.pushed F j ht side E Y u v J' T).to_lattice _ L.ρ L.inj L.stable hh
    exact ⟨⟨T,Z,rz⟩⟩
  intro g I hi
  rw [← B.grid_raw F j ht side Y u v I]
  exact fit I hi g

theorem of_mem (T : B.start.Table F j ht E Y u v J' side B.shift n)
    (mem : ∀ g, ∀ I ⊂ D, ∃ y, B.embed (T.cut.raw g I) = π^L.h • L.inc y) :
    Nonempty (B.Realization F j ht side E Y u v J' n) := by
  refine B.of_fit F j ht side E Y u v J' T ?_
  intro I hi g
  obtain ⟨y,hy⟩ := mem g I hi
  refine ⟨y,?_⟩
  rw [B.grid_raw F j ht side Y u v I,
    (B.pushed F j ht side E Y u v J' T).coefficient I hi,Pi.smul_apply]
  change π^#I • B.embed (T.cut.raw g I) = π^(#I+L.h) • L.inc y
  rw [hy,pow_add π,mul_smul]

end Transport
end QAProbe.Native
#print axioms QAProbe.Native.Transport.equiv
#print axioms QAProbe.Native.Transport.inj
#print axioms QAProbe.Native.Transport.inside_at
#print axioms QAProbe.Native.Transport.column
#print axioms QAProbe.Native.Transport.grid_raw
#print axioms QAProbe.Native.Transport.of_fit
#print axioms QAProbe.Native.Transport.of_mem
