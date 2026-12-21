import Bridge.NorthPrefixPosition

/-!
# Choosing both marked amplitudes for actual pairs

A second pair supplies an auxiliary old prime only if the prefix
is empty. With nonempty prefix we can and do use one of its indices.
Neither choice imposes an extra matching equation.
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


namespace Pairs.Window
open PrimeSwitch

variable {t : Set Nat.Primes} (B : Pairs E p t ι) (j : ι)

theorem exists_oriented : ∃ e : Embeddings, Oriented B j e := by
  let f (q : Nat.Primes) := if q = (B.first j).q then (B.first j).amplitude
    else (B.second j).amplitude
  obtain ⟨e,h,-⟩ := with_amplitudes p Set.univ f
  exact ⟨e,by simpa only [f,ite_eq_left rfl] using h (B.first j).q (Set.mem_univ _),
    by simpa only [f,ite_eq_right (B.apart j j).symm] using h (B.second j).q (Set.mem_univ _)⟩

abbrev oriented := (exists_oriented B j).choose

variable [Nontrivial ι] (T : Set ι) (hj : j ∉ T)

include hj in
theorem auxiliary_exists : ∃ a : ι, a ≠ j ∧ (T.Nonempty → a ∈ T) := by
  by_cases h : T.Nonempty
  · obtain ⟨a,ha⟩ := h
    exact ⟨a,fun e => hj (e ▸ ha),fun _ => ha⟩
  obtain ⟨a,ha⟩ := exists_ne j
  exact ⟨a,ha,fun t => (h t).elim⟩

abbrev at_indices :=
  ofIndices B T hj (auxiliary_exists j T hj).choose (auxiliary_exists j T hj).choose_spec.1

theorem nonempty_prefix (h : T.Nonempty) :
    (at_indices B j T hj).earlier =
      {q | ∃ i ∈ T, q = (B.first i).q ∨ q = (B.second i).q} :=
  by
    ext q
    exact ⟨fun hq => hq.elim (fun eq =>
      ⟨_,(auxiliary_exists j T hj).choose_spec.2 h,Or.inl eq⟩) id,Or.inr⟩

variable [Fintype ι] (α : Additive North.GQ →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => α (ofMul g)))
  (C : Pairs E p (PrimeSwitch.retained p α E) ι) (r : ι)

def at_switch : SwitchInput.Position (PrimeSwitch.input α lc C r) j (oriented C j) :=
  position α lc (at_indices C j T hj) r (exists_oriented C j).choose_spec

variable {R : Type} [CommRing R] (u : ι → R[ε]) (off : ∀ a, a ∉ T → (u a).fst = 0)

include off in
theorem allowed :
    SwitchInput.Supported E p (PrimeSwitch.input α lc C r) u
      (at_switch j T hj α lc C r).S.earlier :=
  supported_of_indices α lc (B := C) r T hj _ (auxiliary_exists j T hj).choose_spec.1 u off

end Pairs.Window
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.Pairs.Window.exists_oriented
#print axioms ECPoints.Global.NorthBridge.Pairs.Window.nonempty_prefix
#print axioms ECPoints.Global.NorthBridge.Pairs.Window.allowed
