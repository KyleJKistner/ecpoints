import Bridge.NorthAssembly

/-!
# Arithmetic simultaneous presentation for an arbitrary old character

The initial support and character, a finite nonempty index type and
an odd irreducible residual representation suffice. The same enlarged
support works at all positive precisions. The family preserves the
given residual subgroup inside the absolute cohomology.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge.SwitchInput
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

open Additive Selmer.Primitive

open Selmer.SwitchRing.Frame.Arithmetic

open Selmer KummerPreimage Signed

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {ι : Type} [Fintype ι] (D : SwitchInput E p ι) (odd : 2 < p.val)
  {t : Set Nat.Primes} (ht : t ⊆ D.s)
  (χ : Additive (GKS (supQ t)) →+ Fin p.val)
  (hc : LC₁ (𝓝) (fun g => χ (ofMul g)))


open ResidualRows

def residualDiagram (K : Coef.Model p.val p.val) :=
  Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet

omit [Fintype ι] in
include odd in
theorem finite_residual : Finite (tupleSel E p (Signed.absolute p D.χ)) := by
  let := D.fs
  let K := Coef.prime p.val
  have := Prime.selmer_finite point D.hp D.M (residualDiagram E p D K) odd (Set.toFinite D.s)
  exact Finite.of_equiv (GlobalSelmer (residualDiagram E p D K)) (D.selmerEquiv E p odd K).toEquiv

variable [DecidableEq ι]

/-- A common geometric family and basis, with the same normalization
site and a compatible trace at every positive precision. -/
def AllLevels : Prop :=
  ∀ (m : ℕ) (hm : 0 < m) (n : ℕ) (bound : m ≤ (p.val-1)*(n+1)),
    Presentation E p D odd (Coef.prime p.val) hm n bound

theorem all_levels : AllLevels E p D odd :=
  fun _ hm n bound => assemble E p D odd (Coef.prime p.val) hm n bound

variable [Nonempty ι] (ht₀ : t.Finite) (hi : (Curve.residual E p).IsIrreducible)

include ht₀ hc hi in
theorem simultaneous :
    ∃ D : SwitchInput E p ι, t ⊆ D.s ∧ Extends E p χ D ∧
      (∀ e : ι → Fin p.val,
        tupleSel E p (Signed.absolute p (total D.χ D.ψ e)) = tupleSel E p (Signed.absolute p χ)) ∧
      Finite (tupleSel E p (Signed.absolute p χ)) ∧
      Nonempty (GlobalSelmer (residualDiagram E p D (Coef.prime p.val)) ≃ₗ[ZMod p]
        tupleSel E p (Signed.absolute p χ)) ∧
      AllLevels E p D odd := by
  obtain ⟨D,sub,ext⟩ := admissible E p ht₀ χ hc (ι := ι) odd hi
  have eq := old_residual E p D odd sub χ hc ext
  exact ⟨D,sub,ext,fun e => (constant_residual E p D odd e).trans eq,
    eq ▸ finite_residual E p D odd,
    ⟨(selmerEquiv E p D odd (Coef.prime p.val)).trans (LinearEquiv.ofEq _ _ eq)⟩,
    all_levels E p D odd⟩

open SAV

include hi in
theorem untwisted (u : Set Nat.Primes) (hu : u.Finite) :
    ∃ D : SwitchInput E p ι, u ⊆ D.s ∧ Extends E p (t := u) 0 D ∧
      (∀ e : ι → Fin p.val,
        tupleSel E p (Signed.absolute p (total D.χ D.ψ e)) = residualSel E p) ∧
      Nonempty (GlobalSelmer (residualDiagram E p D (Coef.prime p.val)) ≃+
        (variety E).Sel ℚ p.val) ∧ AllLevels E p D odd := by
  obtain ⟨D,sub,ext,eq,_,⟨e⟩,h⟩ := simultaneous E p (ι := ι) odd (t := u) 0
    (fun _ => Filter.Eventually.of_forall fun _ => rfl) hu hi
  have hz : tupleSel E p (Signed.absolute p (s := u) 0) = residualSel E p :=
    tupleSel_zero E p
  exact ⟨D,sub,ext,fun i => (eq i).trans hz,
    ⟨(e.trans (LinearEquiv.ofEq _ _ hz)).toAddEquiv.trans (archiveSelmer E p odd)⟩,h⟩

end ECPoints.Global.NorthBridge.SwitchInput

#print axioms ECPoints.Global.NorthBridge.SwitchInput.simultaneous
#print axioms ECPoints.Global.NorthBridge.SwitchInput.untwisted
