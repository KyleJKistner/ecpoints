import Bridge.NorthPrefixWindow

/-!
# Reading a pair in the old arithmetic support

The stage uses exactly the old matching set and the selected earlier
primes. At other silent primes there is no Frobenius condition. The
support test only concerns indices with a nonzero old parameter.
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

variable [Fintype ι] (A : Window B j) (hp : p ∈ t) (e : Embeddings)

def Oriented (B : Pairs E p t ι) (j : ι) (e : Embeddings) : Prop :=
  amplitude p e (B.first j).q = (B.first j).amplitude ∧
  amplitude p e (B.second j).q = (B.second j).amplitude

omit [Fintype ι] in
theorem canonical (h₀ : (B.first j).amplitude = -1) (h₁ : (B.second j).amplitude = -1) :
    Oriented B j point :=
  ⟨(amplitude_point _ _).trans h₀.symm,(amplitude_point _ _).trans h₁.symm⟩

variable (amp : Oriented B j e)

include amp in
theorem delta_on (g : North.GQ) :
    (A.stage hp).delta e (ofMul (π A.support g)) =
      (B.second j).character (ofMul g) - (B.first j).character (ofMul g) := by
  change Mark.etaAt (B.second j).split (amplitude p e (B.second j).q)
    A.marks.q₁.property (ofMul (π A.support g)) -
    Mark.etaAt (B.first j).split (amplitude p e (B.first j).q)
    A.marks.q₀.property (ofMul (π A.support g)) = _
  rw [amp.1,amp.2]
  exact congrArg₂ (· - ·)
    (Mark.etaAt_π (B.second j).split _ A.marks.q₁.property g)
    (Mark.etaAt_π (B.first j).split _ A.marks.q₀.property g)

include amp in
theorem matched : (A.stage hp).Matched e := by
  intro v hv h₀ h₁
  rw [← loc_square _ _ _,A.delta_on hp e amp,sub_eq_zero]
  exact (B.matched j _ (A.active v hv h₀ h₁) _).symm

section Actual

open PrimeSwitch
variable (α : Additive North.GQ →+ Fin p.val) (lc : LC₁ (𝓝) (fun g => α (ofMul g)))
  {C : Pairs E p (PrimeSwitch.retained p α E) ι} (U : Window C j) (r : ι)

abbrev incl := U.subset.trans (PrimeSwitch.enlarge α C)
abbrev here := U.stage (PrimeSwitch.p_mem p α E)

local notation "D" => PrimeSwitch.input α lc C r
local notation "S" => here α U

theorem kept (v : (D).s) (hv : v.val ∉ U.support) : v ∈ (D).quiet :=
  fun h => hv (Or.inl (Or.inl h))

theorem quiet (v : U.support) (hv : Marked.FieldModel.selected U.marks (S).prior v) :
    old (incl α U) v ∈ (D).quiet :=
  C.selected_out _ (U.listed _ hv)

theorem slope (amp : Oriented C j e) (g : GKS (supQ (D).s)) :
    (S).delta e (ofMul (project (incl α U) g)) = (D).ψ j (ofMul g) := by
  obtain ⟨a,rfl⟩ := π_surjective _ g
  change (S).delta e (ofMul (π U.support a)) = _
  rw [U.delta_on _ e amp]
  exact (DFunLike.congr_fun (PrimeSwitch.shift_eq α C j) (ofMul a)).symm

variable {R : Type} [CommRing R] (u : ι → R[ε])

def Carries : Prop :=
  ∀ a, (u a).fst ≠ 0 → (C.first a).q ∈ U.earlier ∧ (C.second a).q ∈ U.earlier

theorem supported (mem : Carries α U u) :
    SwitchInput.Supported E p (D) u U.base := by
  intro q hq g hg a ha
  rw [← loc_square _ _ _]
  have h := DFunLike.congr_fun (PrimeSwitch.shift_eq α C a) (ofMul (North.loc q g))
  have hn : q ∉ U.earlier := fun hm => hq (Or.inr hm)
  obtain ⟨h₀,h₁⟩ := mem a ha
  have ne₀ : q ≠ (C.first a).q := fun e => hn (e.symm ▸ h₀)
  have ne₁ : q ≠ (C.second a).q := fun e => hn (e.symm ▸ h₁)
  rw [AddMonoidHom.sub_apply,(C.first a).char_other ne₀ g hg,
    (C.second a).char_other ne₁ g hg,sub_self] at h
  exact h

end Actual

end Window
end ECPoints.Global.NorthBridge.Pairs
#print axioms ECPoints.Global.NorthBridge.Pairs.Window.matched
#print axioms ECPoints.Global.NorthBridge.Pairs.Window.kept
#print axioms ECPoints.Global.NorthBridge.Pairs.Window.quiet
#print axioms ECPoints.Global.NorthBridge.Pairs.Window.slope
#print axioms ECPoints.Global.NorthBridge.Pairs.Window.supported
