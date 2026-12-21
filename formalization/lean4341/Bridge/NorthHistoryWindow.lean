import Bridge.NorthHistoryPosition
import Bridge.NorthColumnPosition

/-!
# Exactly the old primes for each actual window
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6500
namespace ECPoints.Global.NorthBridge.Pairs
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

open Selmer.ContinuousFibre
open ECPoints.Curve ECPoints.Global.NorthBridge Selmer.ResidualRows
open Selmer.Frobenius DualNumber TrivSqZeroExt
open scoped Selmer.Pairing ECPoints.Tate

open Selmer.ProjectiveTables ScalarRealization.Compact
attribute [local instance] JetRing.finite TraceExtension.dual_finite



open ECPoints.Global.Prime Selmer.SwitchRing.Frame.Arithmetic Signed
open Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix
attribute [local instance] jet_free jet_finite

open ECPoints.Global.Prime.Excision


open Marked.FieldModel Additive
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {ι : Type}
  {t : Set Nat.Primes} {B : Pairs E p t ι} {j : ι}


namespace Window
variable [Finite ι] (A : Window B j)

theorem history_finite : {v : A.base | v.val ∈ A.earlier}.Finite :=
  ((show B.selected.Finite from (Set.finite_range _).union (Set.finite_range _)).subset
    A.selected).preimage Subtype.val_injective.injOn

def historyPrimes : Finset A.base := A.history_finite.toFinset

theorem history_iff (v : A.base) : v ∈ A.historyPrimes ↔ v.val ∈ A.earlier :=
  Set.Finite.mem_toFinset _

variable (hp : p ∈ t)

theorem history_map :
    A.historyPrimes.map (old (A.stage hp).keep) = (A.stage hp).prior := by
  let i : A.base ⊆ A.support := (A.stage hp).keep
  change A.historyPrimes.map (old i) = A.prior
  ext v
  rw [Finset.mem_map,A.prior_iff]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (A.history_iff u).mp hu
  intro hv
  exact ⟨⟨v.val,Or.inr hv⟩,(A.history_iff _).mpr hv,Subtype.ext rfl⟩

end Window
end ECPoints.Global.NorthBridge.Pairs
#print axioms ECPoints.Global.NorthBridge.Pairs.Window.history_map
