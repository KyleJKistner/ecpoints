import Bridge.NorthPrefixPairs

/-!
# Position of a switch in a finite admissible family

This stores only supports and compatibility with the fixed switch
family. It is produced for every pair with another first prime
available, including the initial empty prefix.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6500
namespace ECPoints.Global.NorthBridge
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

namespace SwitchInput

structure Position (D : SwitchInput E p ι) (j : ι) (e : Embeddings) where
  s : Set Nat.Primes
  i : s ⊆ D.s
  kept : ∀ v : D.s, v.val ∉ s → v ∈ D.quiet
  M : Marks s
  S : Prefix.Stage p M
  quiet : ∀ v, selected M S.prior v → old i v ∈ D.quiet
  matched : S.Matched e
  slope : ∀ g, S.delta e (ofMul (project i g)) = D.ψ j (ofMul g)

variable {D : SwitchInput E p ι} {j : ι} {e : Embeddings} (P : Position D j e)

abbrev Position.fs : Fintype P.s :=
  let := D.fs
  (Set.toFinite D.s |>.subset P.i).fintype

end SwitchInput

namespace Pairs.Window
open PrimeSwitch

variable [Fintype ι] (α : Additive North.GQ →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => α (ofMul g)))
  {B : Pairs E p (PrimeSwitch.retained p α E) ι} {j : ι} (U : Window B j)
  (r : ι) {e : Embeddings}

def position (amp : Oriented B j e) : SwitchInput.Position (PrimeSwitch.input α lc B r) j e where
  s := U.support
  i := incl α U
  kept := kept α lc U r
  M := U.marks
  S := here α U
  quiet := quiet α lc U r
  matched := U.matched (PrimeSwitch.p_mem p α E) e amp
  slope := slope e α lc U r amp

variable (T : Set ι) (hj : j ∉ T) (a : ι) (ha : a ≠ j)
  {R : Type} [CommRing R] (u : ι → R[ε])
  (off : ∀ i, i ∉ T → (u i).fst = 0)

include off in
theorem supported_of_indices : SwitchInput.Supported E p (PrimeSwitch.input α lc B r)
    u (ofIndices B T hj a ha).base := by
  apply supported α lc (ofIndices B T hj a ha) r
  intro i hi
  have h : i ∈ T := by_contra fun h => hi (off i h)
  exact ⟨Or.inr ⟨i,h,Or.inl rfl⟩,Or.inr ⟨i,h,Or.inr rfl⟩⟩

omit [Fintype ι] in
theorem of_indices_exact (h : a ∈ T) :
    (ofIndices B T hj a ha).earlier =
      {q | ∃ i ∈ T, q = (B.first i).q ∨ q = (B.second i).q} := by
  ext q
  exact ⟨fun hq => hq.elim (fun eq => ⟨a,h,Or.inl eq⟩) id,Or.inr⟩

end Pairs.Window
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.Pairs.Window.position
#print axioms ECPoints.Global.NorthBridge.Pairs.Window.supported_of_indices
#print axioms ECPoints.Global.NorthBridge.Pairs.Window.of_indices_exact
