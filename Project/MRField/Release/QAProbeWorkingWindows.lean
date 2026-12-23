import MRField.Release.QAProbeNativePuncture
import MRField.Release.QAProbeWorkingSource

/-! Specialization to the two actual working cochains at matrix vertices.
Both projection identifications and the switch ratio are automatic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 8500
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
open Inflation
open MRScout.Orient MRScout.Orientation
namespace Sheets.Pair
variable {S : Shape A m t W} {U₀ : Sheets S} {R : S.Form} {E : ByOption F}
    {M n : ℕ} {Y : F.Matrix M} {u v : Fin l → Fin M}
    (B : U₀.Pair F E Y u v W.J n)
local notation "D" => U₀.design F E
local notation "u₀" => F.corner Y u
local notation "v₀" => F.corner Y v

theorem switch :
    B.x.Z.Switch (p^(m+1)) (F.χ (face F u₀ v₀ {S.z}) / F.χ u₀) := by
  rw [grid_face]
  exact B.x.realization.rotation S.ht

variable {hn : 1 < p^(m+1)} {menu : Catalogue K}
    (w₀ w₁ : F.Marked hn S.z (Catalogue.marks F menu))

structure Windows (R : S.Form) where
  T : S.Actions R F Y u v
  sel₀ : Chosen w₀ p
  sel₁ : Chosen w₁ p
  px : QACorner.Point.Conditions k (Coeff.O p t) S.left.U
  py : QACorner.Point.Conditions k (Coeff.O p t) S.right.U
  region : (B.primal T).Region R.f S.kill (B.dual T) ((D).sites u₀ v₀)
    (QACorner.point sel₀.point) (QACorner.point sel₁.point) px py
  left : (B.primal T).Window (QACorner.point sel₀.point) (QACorner.point sel₁.point) px
  right : (B.dual T).Window (QACorner.point sel₀.point) (QACorner.point sel₁.point) py

variable [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]

theorem compare (tests : B.Windows w₀ w₁ R) (inc : menu.Includes (D).singles)
    (hi : i ≠ 0) (odd : Odd p)
    (first : F.unmark hn S.z (Catalogue.marks F menu) w₀ = (u₀) S.z)
    (last : F.unmark hn S.z (Catalogue.marks F menu) w₁ = (v₀) S.z)
    (apart : F.prime ((u₀) S.z) ≠ F.prime ((v₀) S.z)) :
    (D).reading u₀ v₀ (incl h (Catalogue.point F menu w₁)) =
    (D).reading u₀ v₀ (incl h (Catalogue.point F menu w₀)) :=
  (D).puncture u₀ v₀ R.f S.kill (B.primal tests.T) (B.dual tests.T) _ _
    (B.matchesPair tests.T) w₀ w₁ tests.sel₀ tests.sel₁ tests.px tests.py inc hi odd first last apart
    (B.ontoX tests.T) (B.ontoY tests.T) tests.T.paired (fun g j _ => B.opposite g j)
    B.x.continuous B.y.continuous (B.x.slope_continuous S.z) B.switch
    tests.region tests.left tests.right

end Sheets.Pair
end QAProbe.Native
#print axioms QAProbe.Native.Sheets.Pair.switch
#print axioms QAProbe.Native.Sheets.Pair.compare
