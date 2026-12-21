import Bridge.NorthSwitch
import Bridge.NorthDuality

/-!
# Inputs for the signed family over the actual restricted Galois group

Assemble the enlarged support, both marked primes, the zero conditions
on the selected primes, and the local constancy and matching conditions.
Any finite starting support and any fixed character on its restricted
Galois group are allowed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

open Additive Selmer.Primitive

open Selmer.SwitchRing.Frame.Arithmetic

structure SwitchInput (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (ι : Type) where
  s : Set Nat.Primes
  fs : Fintype s
  hp : p ∈ s
  good : ∀ q ∉ s, Ramification.Good E q
  M : Prime.Marks s
  quiet : Set s
  h0 : M.q₀ ∈ quiet
  h1 : M.q₁ ∈ quiet
  p_out : (⟨p,hp⟩ : s) ∉ quiet
  hquiet : ∀ v ∈ quiet, Quiet E p v.val
  χ : Additive (GKS (supQ s)) →+ Fin p.val
  ψ : ι → Additive (GKS (supQ s)) →+ Fin p.val
  lc : LC₁ (𝓝) (fun g => χ (.ofMul g))
  lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g))
  fixed : ∀ v ∉ quiet, ∀ g, ν ψ ((Prime.sites point M).loc v g) = 1

namespace Pairs
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {t : Set Nat.Primes} {ι : Type} (B : Pairs E p t ι)
  (χ : Additive (GKS (supQ t)) →+ Fin p.val)
  (hc : LC₁ (𝓝) (fun g => χ (ofMul g)))

def quiet : Set B.support := {v | v.val ∈ B.selected}

theorem hquiet : ∀ v ∈ B.quiet, Quiet E p v.val :=
  fun v hv => B.selected_quiet v.val hv

theorem h0 (i : ι) : (B.marks i).q₀ ∈ B.quiet := B.first_selected i
theorem h1 (i : ι) : (B.marks i).q₁ ∈ B.quiet := B.second_selected i

theorem p_out (hp : p ∈ B.support) : (⟨p,hp⟩ : B.support) ∉ B.quiet :=
  fun hv => (B.hquiet _ hv).away rfl

theorem fixed (i : ι) : ∀ v ∉ B.quiet, ∀ g, ν B.delta
    ((Prime.sites point (B.marks i)).loc v g) = 1 :=
  fun v hv => by_contra (fun h => hv (B.changed_selected v h))

variable [Fintype ι]
  (ht : t.Finite) (hp : p ∈ t) (good : ∀ q ∉ t, Ramification.Good E q)

def input (i : ι) : SwitchInput E p ι where
  s := B.support
  fs := (B.finite ht).fintype
  hp := B.subset hp
  good q hq := good q (fun h => hq (B.subset h))
  M := B.marks i
  quiet := B.quiet
  h0 := B.h0 i
  h1 := B.h1 i
  p_out := B.p_out _
  hquiet := B.hquiet
  χ := B.base χ
  ψ := B.delta
  lc := B.base_lc χ hc
  lcψ := B.delta_lc
  fixed := B.fixed i

end Pairs

namespace SwitchInput

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {t : Set Nat.Primes} (ht : t.Finite)
  (χ : Additive (GKS (supQ t)) →+ Fin p.val)
  (hc : LC₁ (𝓝) (fun g => χ (ofMul g)))
  {ι : Type} [Fintype ι] [Nonempty ι]
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)

/-- All original primes are retained away from the selected quiet sites.
At every site outside the selected set the whole family restricts to
the original character. Different coefficient vectors give distinct
characters. -/
def Extends (D : SwitchInput E p ι) : Prop :=
  (∀ v ∈ t, ∃ w : D.s, w.val = v ∧ w ∉ D.quiet) ∧
  Injective (total D.χ D.ψ) ∧
  ∀ w ∉ D.quiet, ∀ e : ι → Fin p.val, ∀ j : North.GLoc w.val,
    total D.χ D.ψ e (.ofMul ((Prime.sites point D.M).loc w j)) =
      χ (.ofMul (Prime.loc point t w.val j))

omit [Nonempty ι] in
theorem Extends.baseline {D : SwitchInput E p ι} (h : Extends E p χ D)
    (w : D.s) (hw : w ∉ D.quiet) (j : North.GLoc w.val) :
    D.χ (.ofMul ((Prime.sites point D.M).loc w j)) =
      χ (.ofMul (Prime.loc point t w.val j)) := by
  have a := h.2.2 w hw 0 j
  simpa only [total_apply,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero] using a

include ht hc odd hi in
theorem admissible_avoiding {u : Set Nat.Primes} (hu : u.Finite)
    (m : ℕ) (hm : 0 < m) :
    ∃ D : SwitchInput E p ι, t ⊆ D.s ∧ Extends E p χ D ∧
      ∀ v ∈ D.quiet, v.val ∉ u ∧ v.val.val ≡ 1 [MOD m] := by
  obtain ⟨s,fs,sub,hp,_,good⟩ := good_support E p odd ht
  obtain ⟨B,hB⟩ := Pairs.choose_zero E p fs hu odd hi m hm (fun _ : ι => 1) (fun _ => 1)
  let χ' := χ.comp (MonoidHom.toAdditive (Prime.project sub))
  have hc' : LC₁ (𝓝) (fun g => χ' (ofMul g)) :=
    fun g => ((projection_quotient (includePlaces sub)).continuous.tendsto g).eventually (hc _)
  let i : ι := Classical.arbitrary ι
  let D := B.input χ' hc' fs hp good i
  refine ⟨D,sub.trans B.subset,⟨?_,B.independent χ',?_⟩,?_⟩
  · intro v hv
    exact ⟨⟨v,B.subset (sub hv)⟩,rfl,fun hw => B.selected_out v hw (sub hv)⟩
  · intro w hw e j
    have hv : w.val ∈ s := by_contra (fun h => hw ((B.partition w).mpr h))
    exact B.old_loc χ' e (fun i => (hB i).2.2.2.2.2.2.1) hv j
  · intro v hv
    change v.val ∈ B.selected at hv
    rcases hv with ⟨l,h⟩|⟨l,h⟩
    · rw [← show (B.first l).q = v.val from h]
      exact ⟨(hB l).2.2.1,(hB l).2.2.2.2.1⟩
    · rw [← show (B.second l).q = v.val from h]
      exact ⟨(hB l).2.2.2.1,(hB l).2.2.2.2.2.1⟩

include ht hc odd hi in
theorem admissible :
    ∃ D : SwitchInput E p ι, t ⊆ D.s ∧ Extends E p χ D := by
  obtain ⟨D,hs,he,_⟩ := admissible_avoiding E p ht χ hc (ι := ι) odd hi ht 1 one_pos
  exact ⟨D,hs,he⟩

end SwitchInput
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.Pairs.input
#print axioms ECPoints.Global.NorthBridge.SwitchInput.admissible
