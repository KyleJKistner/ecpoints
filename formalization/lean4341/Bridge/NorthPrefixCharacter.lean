import Bridge.NorthRead
import Bridge.PrimePrefixAction

/-!
# The prefix character on the old arithmetic support

Only the nonzero old parameters must be unramified away from the old
support. The new mark and every unused switch disappear on projection
to the constant coefficient.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6500
namespace ECPoints.Global.NorthBridge.SwitchInput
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

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {ι : Type} (D : SwitchInput E p ι)

  [Fintype ι] {s : Set Nat.Primes}
  {R : Type} [CommRing R]
  (u : ι → R[ε]) (sq : ∀ j, u j ^ 2 = 0) (ch : (p.val : R[ε]) = 0)

open Additive

omit [Fintype ι] in
include sq in
private theorem fst_square (i : ι) : (u i).fst ^ 2 = 0 :=
  (map_pow (fstHom R R R) (u i) 2).symm.trans
    ((congrArg (fstHom R R R) (sq i)).trans (map_zero _))

include ch in
private theorem fst_char : (p.val : R) = 0 :=
  (map_natCast (fstHom R R R) p.val).symm.trans
    ((congrArg (fstHom R R R) ch).trans (map_zero _))

abbrev weight : Switches ι p.val →* R :=
  «prefix» (fun i => (u i).fst) (fst_square u sq) (fst_char p ch)

theorem weight_apply (g : Switches ι p.val) :
    weight p u sq ch g = («prefix» u sq ch g).fst := by
  change _ = fstHom R R R («prefix» u sq ch g)
  rw [weight,prefix_apply,prefix_apply,map_prod]
  exact Finset.prod_congr rfl fun i _ =>
    by rw [map_add,map_one,map_nsmul]; rfl

theorem weight_residue [Algebra (ZMod p) R] (σ : R →ₐ[ZMod p] ZMod p) (g : Switches ι p.val) :
    σ (weight p u sq ch g) = 1 := by
  apply prefix_residue _ _ _ σ.toRingHom
  intro i
  apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
  rw [← map_pow,fst_square u sq,map_zero]

theorem weight_unitary [StarRing R] (neg : ∀ i, star (u i).fst = -(u i).fst)
    (g : Switches ι p.val) :
    weight p u sq ch g * star (weight p u sq ch g) = 1 :=
  prefix_unitary _ _ _ neg _

def Supported (s : Set Nat.Primes) : Prop :=
  ∀ q ∉ s, ∀ g ∈ North.inertia q, ∀ j, (u j).fst ≠ 0 →
    D.ψ j (ofMul (loc point D.s q g)) = 0

abbrev topWeight := (weight p u sq ch).comp (ν D.ψ)
abbrev rawWeight := (topWeight E p D u sq ch).comp (π D.s)

theorem rawWeight_lc : IsLocallyConstant (rawWeight E p D u sq ch) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h := (Filter.eventually_all.mpr fun i => D.lcψ i (π D.s g))
  apply ((π_quotient D.s).continuous.continuousAt.eventually h).mono
  intro j he
  apply congrArg (weight p u sq ch)
  apply Multiplicative.toAdd.injective
  exact funext fun i => congrArg Neg.neg (he i)

variable (supp : Supported E p D u s)

include supp in
theorem rawWeight_unramified : Unramified s (rawWeight E p D u sq ch) := by
  intro q hq g hg
  change weight p u sq ch (ν D.ψ (π D.s (North.loc q g))) = 1
  rw [loc_square,weight,prefix_apply]
  apply Finset.prod_eq_one
  intro j _
  by_cases he : (u j).fst = 0
  · rw [he,smul_zero,add_zero]
  · change 1 + (-(D.ψ j (ofMul (loc point D.s q g)))).val • (u j).fst = 1
    rw [supp q hq g hg j he,neg_zero,Fin.val_zero,zero_smul,add_zero]

def characterOn : GKS (supQ s) →* R :=
  factor (rawWeight E p D u sq ch) (rawWeight_lc E p D u sq ch)
    (rawWeight_unramified E p D u sq ch supp)

local notation "Θ" => characterOn E p D u sq ch supp

theorem characterOn_apply (i : s ⊆ D.s) (g : GKS (supQ D.s)) :
    (Θ) (project i g) = («prefix» u sq ch (ν D.ψ g)).fst := by
  obtain ⟨g,rfl⟩ := π_surjective D.s g
  change (Θ) (π s g) = _
  rw [characterOn,factor_π]
  exact weight_apply p u sq ch _

theorem characterOn_lc : LC₁ (𝓝) (Θ) :=
  (IsLocallyConstant.iff_eventually_eq _).mp (factor_lc _ _ _)

theorem characterOn_local (q : Nat.Primes) (g : North.GLoc q)
    (h : ν D.ψ (loc point D.s q g) = 1) :
    (Θ) (loc point s q g) = 1 := by
  rw [← loc_square s q g,characterOn,factor_π]
  change weight p u sq ch (ν D.ψ (π D.s (North.loc q g))) = 1
  rw [loc_square,h,map_one]

theorem characterOn_residue [Algebra (ZMod p) R] (σ : R →ₐ[ZMod p] ZMod p)
    (g : GKS (supQ s)) : σ ((Θ) g) = 1 := by
  obtain ⟨g,rfl⟩ := π_surjective s g
  rw [characterOn,factor_π]
  exact weight_residue p u sq ch σ _

theorem characterOn_unitary [StarRing R] (neg : ∀ i, star (u i).fst = -(u i).fst)
    (g : GKS (supQ s)) : (Θ) g * star ((Θ) g) = 1 := by
  obtain ⟨g,rfl⟩ := π_surjective s g
  rw [characterOn,factor_π]
  exact weight_unitary p u sq ch neg _

end ECPoints.Global.NorthBridge.SwitchInput
#print axioms ECPoints.Global.NorthBridge.SwitchInput.characterOn_apply
#print axioms ECPoints.Global.NorthBridge.SwitchInput.characterOn_lc
#print axioms ECPoints.Global.NorthBridge.SwitchInput.characterOn_local
#print axioms ECPoints.Global.NorthBridge.SwitchInput.characterOn_residue
#print axioms ECPoints.Global.NorthBridge.SwitchInput.characterOn_unitary
