import MRField.Release.QAProbeShape
import MRField.Release.QAProbeNativePair

/-! The paired level data required for all old boxes. Tables, the
reduction maps and the cochain choices are fixed by the shape. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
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


open MRScout MRScout.Tower MRScout.Reduction MRScout.Scalar QACorner
namespace Shape
variable (S : Shape A m t W)
omit [NumberField k] in
theorem kill (x : level S.left.δ 1) : p • x = 0 := by
  apply S.left.ξ.injective
  rw [map_nsmul,map_zero,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]

structure Form where
  d : ℕ
  tower : Family S.left.δ (Additive (AlgebraicClosure k)ˣ)
  f : Cover tower S.right.δ d
  pairing : ∀ x y, Residue.add f S.kill x y = MRChecks.Layout.β W (S.left.ξ x) (S.right.ξ y)

variable (R : S.Form) (F : r.Panel e.event) (E : ByOption F)
    {M n : ℕ} (Y₀ : F.Matrix M) (u v : Fin l → Fin M)

structure Actions where
  ρ : DiscreteAction (SAV.GK k) S.left.M
  σ : DiscreteAction (SAV.GK k) S.right.M
  sx : ρ.stable S.left.δ
  sy : σ.stable S.right.δ
  first : S.left.AtVertex F S.z S.ht S.sign Y₀ u v W.J ρ
  second : S.right.AtVertex F S.z S.ht (!S.sign) Y₀ u v W.J σ
  paired : QACorner.Paired R.f sx sy (1+(#W.J+1))

namespace Pair
variable {S R F E Y₀ u v} (B : S.Pair F E Y₀ u v W.J n)
    (T : S.Actions R F Y₀ u v)

abbrev primal := B.x.projection T.sx T.first
abbrev dual := B.y.projection T.sy T.second

local notation "D" => S.design F E
local notation "u₀" => F.corner Y₀ u
local notation "v₀" => F.corner Y₀ v

theorem matchesPair :
    Matches R.f S.kill (B.primal T) (B.dual T) S.left.ξ S.right.ξ ((D).val u₀ v₀) := by
  refine ⟨R.pairing,?_⟩
  intro g I hi
  have hp := proper S.z_out hi
  exact Prod.ext (B.x.coeff_eq T.sx T.first I hp g).symm
    (B.y.coeff_eq T.sy T.second I hp g).symm

theorem ontoX : Function.Surjective (B.primal T).red :=
  LevelSide.onto (L := T.sx) S.left.q (B.x.compatible T.first)

theorem ontoY : Function.Surjective (B.dual T).red :=
  LevelSide.onto (L := T.sy) S.right.q (B.y.compatible T.second)

abbrev Source : Prop := (B.primal T).Source R.f S.kill (B.dual T) ((D).sites u₀ v₀)

abbrev Retained : Prop := (B.primal T).oldPlaces R.f S.kill (B.dual T) ((D).sites u₀ v₀)

def box (src : B.Source T) : (D).BoxAt u₀ v₀ :=
  (B.matchesPair T).build (B.ontoX T) (B.ontoY T) src

theorem selected (g : G₀) :
    (D).reading u₀ v₀ g =
      (B.primal T).oldPrimitive R.f S.kill (B.dual T) ((D).sites u₀ v₀) ((Arch.group k).symm g) :=
  (B.matchesPair T).selected _ g

end Pair
end Shape
end QAProbe.Native
#print axioms QAProbe.Native.Shape.kill
#print axioms QAProbe.Native.Shape.Pair.primal
#print axioms QAProbe.Native.Shape.Pair.dual
#print axioms QAProbe.Native.Shape.Pair.matchesPair
#print axioms QAProbe.Native.Shape.Pair.ontoX
#print axioms QAProbe.Native.Shape.Pair.ontoY
#print axioms QAProbe.Native.Shape.Pair.box
#print axioms QAProbe.Native.Shape.Pair.selected
