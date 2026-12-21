import Bridge.NorthHistoryLocal
import Bridge.NorthHistoryClasses
import Bridge.PrimeHistoryModel

/-!
# A common old table with arbitrary intrinsic residual conditions

Fix the residual tests as actual subspaces of local cohomology. This
covers primitive prime-power tests, without reducing the underlying
character to its first digit. Changing the old short presentation, its marks
or its fillers therefore leaves the set of possible global columns fixed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve Selmer Primitive Bar Boundary ContinuousFibre ResidualRows
open ECPoints.Local.Points FibreSubgroup AllPlaces
open scoped Classical ECPoints.Tate


open ECPoints.Global.Prime ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame Frobenius

namespace CommonHistory
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (s : Set Nat.Primes) (α : ∀ q, Submodule (ZMod p) (classesAt E p q))
  {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  (ψ : North.GQ →* R)

structure Source where
  marks : Prime.Marks s
  hp : p ∈ s
  allowed : Allowed E p s
  F : Diagram (Prime.sites point marks) (action E p allowed) (𝓝) (fun _ => 𝓝)
  short : ∀ v, (F.pos v).u2 = ⊥
  images : ∀ v, realizesAt E p marks α F v
  β : GKS (supQ s) →* Module.End R (Two → R)
  old : ∀ g, β (π s g) = Prefix.extend (Curve.residual E p) ψ g
  lc : LC₁ (𝓝) β
  fixed : Constants.Fixed F (Read.inc (ZMod p) R) β
  data : OldContinuous.Data (Constants.diagram F (Read.inc (ZMod p) R) lc fixed)
    (form R) (Prefix.line hp R)

namespace Source
variable {E p s α ψ} (S T : Source E p s α ψ) {d : ℕ}

abbrev chart := Constants.diagram S.F (Read.inc (ZMod p) R) S.lc S.fixed
abbrev Columns (d : ℕ) := OldContinuous.Columns S.chart (Fin d)

theorem same_action : S.β = T.β := by
  apply MonoidHom.ext
  intro g
  obtain ⟨g,rfl⟩ := π_surjective s g
  exact (S.old g).trans (T.old g).symm

theorem copy (x : S.Columns d) : ∃ y : T.Columns d, y.global = x.global :=
  History.transfer S.F T.F (Read.inc (ZMod p) R) S.lc T.lc S.fixed T.fixed S.short rfl
    (same_action S T) (fun v z => (T.images v z).mpr ∘ (S.images v z).mp) x

variable (odd : 2 < p.val) [FiniteDimensional (ZMod p) R] (U : Finset s)

abbrev table (x : S.Columns d) : Cochain (form R) (GKS (supQ s)) (Fin d) :=
  History.oldTable S.marks S.hp odd S.chart (fun _ => rfl) S.data x U

theorem same_table (x : S.Columns d) (y : T.Columns d) (h : x.global = y.global) :
    S.table odd U x = T.table odd U y :=
  History.oldTable_eq S.marks S.hp odd S.chart (fun _ => rfl) S.data x U T.marks T.chart
    (fun _ => rfl) T.data y (same_action S T) h


variable (σ : R →ₐ[ZMod p] ZMod p)
  (b : Fin d → residualH1 E p)

structure Lift where
  x : S.Columns d
  reps : ∀ i, AbsoluteFrame.Represents E p (fun g => Prefix.reduce σ (x.global (π s g) i)) (b i)

namespace Lift
variable {σ b S} (x : S.Lift σ b)

def move : T.Lift σ b where
  x := (S.copy T x.x).choose
  reps i := by rw [(S.copy T x.x).choose_spec]; exact x.reps i

omit [FiniteDimensional (ZMod p) R] in
theorem move_global : (move T x).x.global = x.x.global := (S.copy T x.x).choose_spec

theorem move_table : T.table odd U (move T x).x = S.table odd U x.x :=
  T.same_table S odd U _ _ (move_global T x)

end Lift
end Source
end CommonHistory
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.CommonHistory.Source.copy
#print axioms ECPoints.Global.NorthBridge.CommonHistory.Source.same_table

#print axioms ECPoints.Global.NorthBridge.CommonHistory.Source.Lift.move_table
