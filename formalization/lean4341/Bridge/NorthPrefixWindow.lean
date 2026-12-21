import Bridge.NorthAdmissible
import Bridge.NorthPrefixAction

/-!
# A single prefix of a family of admissible switches

For a nonempty old prefix, the first prime of any old pair supplies
the second auxiliary site beside p. For an empty prefix, one first
prime of another pair suffices. The latter is an old quiet place with
zero parameter. No future second prime has to be used.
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

structure Window (B : Pairs E p t ι) (j : ι) where
  earlier : Set Nat.Primes
  selected : earlier ⊆ B.selected
  fresh₀ : (B.first j).q ∉ earlier
  fresh₁ : (B.second j).q ∉ earlier
  extra : Nat.Primes
  mem : extra ∈ earlier

namespace Window

def ofIndices (B : Pairs E p t ι) (T : Set ι) (hj : j ∉ T)
    (a : ι) (ha : a ≠ j) : Window B j where
  earlier := {q | q = (B.first a).q ∨ ∃ i ∈ T, q = (B.first i).q ∨ q = (B.second i).q}
  selected := by
    rintro q (rfl | ⟨i,_,rfl | rfl⟩)
    · exact B.first_selected a
    · exact B.first_selected i
    · exact B.second_selected i
  fresh₀ := by
    rintro (h | ⟨i,hi,h | h⟩)
    · exact ha (B.first_inj h.symm)
    · exact hj ((B.first_inj h).symm ▸ hi)
    · exact B.apart _ _ h
  fresh₁ := by
    rintro (h | ⟨i,hi,h | h⟩)
    · exact B.apart _ _ h.symm
    · exact B.apart _ _ h.symm
    · exact hj ((B.second_inj h).symm ▸ hi)
  extra := (B.first a).q
  mem := Or.inl rfl

variable (A : Window B j)

def base := t ∪ A.earlier

def support := A.base ∪ {(B.first j).q, (B.second j).q}

theorem subset : A.support ⊆ B.support := by
  rintro q ((h|h)|h)
  · exact B.subset h
  · exact Or.inr (A.selected h)
  rcases h with rfl|h
  · exact B.first_mem j
  · exact h.symm ▸ B.second_mem j

theorem fresh_left : (B.first j).q ∉ A.base :=
  fun h => h.elim (B.first_out _) A.fresh₀

theorem fresh_right : (B.second j).q ∉ A.base :=
  fun h => h.elim (B.second_out _) A.fresh₁

def marks : Marks A.support where
  q₀ := ⟨(B.first j).q,Or.inr (Or.inl rfl)⟩
  q₁ := ⟨(B.second j).q,Or.inr (Or.inr rfl)⟩
  distinct h := B.apart _ _ (congrArg Subtype.val h)

variable (hp : p ∈ t)

def old_marks : Marks A.base where
  q₀ := ⟨p,Or.inl hp⟩
  q₁ := ⟨A.extra,Or.inr A.mem⟩
  distinct h := B.selected_out _ (A.selected A.mem) (by
    have he : p = A.extra := congrArg Subtype.val h
    rw [← he]; exact hp)

variable [Finite ι]

theorem prior_finite : {v : A.support | v.val ∈ A.earlier}.Finite :=
  ((show B.selected.Finite from (Set.finite_range _).union (Set.finite_range _)).subset
    A.selected).preimage Subtype.val_injective.injOn

def prior : Finset A.support := A.prior_finite.toFinset

theorem prior_iff (v : A.support) : v ∈ A.prior ↔ v.val ∈ A.earlier :=
  Set.Finite.mem_toFinset _

theorem listed (v : A.support) (h : Marked.FieldModel.selected A.marks A.prior v) : v.val ∈ B.selected := by
  rcases h with h|rfl|rfl
  · exact A.selected ((A.prior_iff v).mp h)
  · exact B.first_selected _
  · exact B.second_selected _

theorem active (v : A.support) (hv : v ∉ A.prior) (hl : v ≠ A.marks.q₀) (hr : v ≠ A.marks.q₁) :
    v.val ∈ t := by
  rcases v.property with (h|h)|h
  · exact h
  · exact (hv ((A.prior_iff _).mpr h)).elim
  rcases h with h|h
  · exact (hl (Subtype.ext h)).elim
  · exact (hr (Subtype.ext h)).elim

def stage : Prefix.Stage p A.marks where
  earlier := A.base
  marks := A.old_marks hp
  keep := Set.subset_union_left
  hp := Or.inl hp
  fresh₀ := A.fresh_left
  fresh₁ := A.fresh_right
  prior := A.prior
  apart v := by
    have h := (A.prior_iff _).mp v.property
    constructor
    · intro e; rw [e] at h; exact A.fresh₀ h
    · intro e; rw [e] at h; exact A.fresh₁ h
  split v h := by
    rcases A.listed v h with ⟨i,hi⟩|⟨i,hi⟩
    · rw [← hi]; exact (B.first i).split
    · rw [← hi]; exact (B.second i).split
  retained v hv hl hr := Or.inl (A.active v hv hl hr)

end Window
end ECPoints.Global.NorthBridge.Pairs
#print axioms ECPoints.Global.NorthBridge.Pairs.Window.ofIndices
#print axioms ECPoints.Global.NorthBridge.Pairs.Window.stage
