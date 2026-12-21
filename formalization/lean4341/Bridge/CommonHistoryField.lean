import Bridge.CommonHistoryHeader
import Bridge.PrimeHistoryClasses

/-!
# Degree and ramification on the common old support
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
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {s : Set Nat.Primes} {α : ∀ q, Submodule (ZMod p) (classesAt E p q)}
  {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  {ψ : North.GQ →* R} {T : Type}


namespace Source

variable (S : Source E p s α ψ) (L : S.Directions T)
  (odd : 2 < p.val) [FiniteDimensional (ZMod p) R]
  {d : ℕ} (x : S.Columns d) (U : Finset s) [Finite T] [Finite R]

local notation "m" => recording S L odd x U

abbrev sampling :=
  Marked.FieldModel.choose (m).π (m).onto (recorded_lc S L odd x U)

local notation "F₀" => sampling S L odd x U

theorem degree :
    Module.finrank ℚ (F₀).K ≤ Nat.card (History.LinearGroup p) * p.val ^ Nat.card T *
      Nat.card R ^ (2 * d + d ^ 2) :=
  (History.field_degree (F₀)).trans_le (recorded_degree S L odd x U)

omit [Finite R] in
theorem contains : (tateRoot p.val : ℂ) ∈ (F₀).K := by
  apply History.contains_roots (F₀) S.hp
  exact fun g h e => S.header_char L g h (congrArg (m).projected e)

omit [Finite R] in
theorem unramified (q : Nat.Primes) (hq : q ∉ s)
    (i : qbar →+* Qpbar q) (g : GQp q) (hg : g ∈ North.inertia q) :
    resQ i g ∈ GK (F₀).K :=
  History.unramified (F₀) q hq i g hg

end Source
end CommonHistory
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.CommonHistory.Source.degree
#print axioms ECPoints.Global.NorthBridge.CommonHistory.Source.contains
#print axioms ECPoints.Global.NorthBridge.CommonHistory.Source.unramified
