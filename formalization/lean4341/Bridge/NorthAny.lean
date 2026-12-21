import Bridge.NorthResult

/-!
# Starting with any locally constant character on the absolute group

All specializations preserve the prescribed character on the requested
finite list of local groups. There is no choice of initial support,
basis, coefficient ring, trace or arithmetic frame in the hypotheses.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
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


open ResidualRows
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (α : Additive North.GQ →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => α (ofMul g)))
  {u : Set Nat.Primes} (hu : u.Finite)

include lc hu in
theorem supported :
    ∃ (t : Set Nat.Primes) (χ : Additive (GKS (supQ t)) →+ Fin p.val),
      t.Finite ∧ u ⊆ t ∧ LC₁ (𝓝) (fun g => χ (ofMul g)) ∧ Signed.absolute p χ = α := by
  let r : North.GQ →* Multiplicative (Fin p.val) := MonoidHom.toAdditiveLeft.symm α
  have hr : IsLocallyConstant r := (IsLocallyConstant.iff_eventually_eq _).mpr lc
  let B := {q | ¬∀ j ∈ North.inertia q, r (North.loc q j) = 1}
  have hf : B.Finite := eventually_cofinite.mp (unramified_eventually r hr)
  have h : Unramified (u ∪ B) r := by
    intro q hq
    exact by_contra fun h => hq (Or.inr h)
  let χ := MonoidHom.toAdditiveLeft (factor r hr h)
  refine ⟨u ∪ B,χ,hu.union hf,Set.subset_union_left,?_,?_⟩
  · exact (IsLocallyConstant.iff_eventually_eq _).mp (factor_lc r hr h)
  · exact AddMonoidHom.ext fun g => factor_π r hr h g.toMul

variable {ι : Type} [Fintype ι] (D : SwitchInput E p ι)

def specializations (e : ι → Fin p.val) : Additive North.GQ →+ Fin p.val :=
  Signed.absolute p (total D.χ D.ψ e)

theorem distinct (inj : Injective (total D.χ D.ψ)) :
    Injective (specializations E p D) := by
  intro i j e
  apply inj
  apply AddMonoidHom.ext
  intro g
  obtain ⟨x,hx⟩ := π_surjective D.s g.toMul
  change total D.χ D.ψ i (ofMul g.toMul) = total D.χ D.ψ j (ofMul g.toMul)
  rw [← hx]
  exact DFunLike.congr_fun e (ofMul x)

theorem loc_specialization (v : D.s) (j : North.GLoc v.val) (e : ι → Fin p.val) :
    specializations E p D e (ofMul (North.loc v.val j)) =
      total D.χ D.ψ e (ofMul ((Prime.sites point D.M).loc v j)) :=
  congrArg (fun g => total D.χ D.ψ e (ofMul g)) (loc_square D.s v.val j)

variable [Nonempty ι] [DecidableEq ι]
  (odd : 2 < p.val) (hi : (Curve.residual E p).IsIrreducible)

include lc hu hi in
theorem absolute_family :
    ∃ D : SwitchInput E p ι, u ⊆ D.s ∧ Injective (specializations E p D) ∧
      (∀ q ∈ u, ∀ j : North.GLoc q, ∀ e,
        specializations E p D e (ofMul (North.loc q j)) = α (ofMul (North.loc q j))) ∧
      (∀ e, tupleSel E p (specializations E p D e) = tupleSel E p α) ∧
      Finite (tupleSel E p α) ∧
      Nonempty (GlobalSelmer (residualDiagram E p D (Coef.prime p.val)) ≃ₗ[ZMod p]
        tupleSel E p α) ∧ AllLevels E p D odd := by
  obtain ⟨t,χ,ht,sub,hc,rfl⟩ := supported p α lc hu
  obtain ⟨D,inc,ext,eq,fin,I,A⟩ := simultaneous E p (ι := ι) odd χ hc ht hi
  refine ⟨D,sub.trans inc,distinct E p D ext.2.1,?_,eq,fin,I,A⟩
  intro q hq j e
  obtain ⟨v,rfl,hv⟩ := ext.1 q (sub hq)
  rw [loc_specialization,ext.2.2 v hv e j]
  exact congrArg (fun g => χ (ofMul g)) (loc_square t v.val j).symm

end ECPoints.Global.NorthBridge.SwitchInput

#print axioms ECPoints.Global.NorthBridge.SwitchInput.supported
#print axioms ECPoints.Global.NorthBridge.SwitchInput.absolute_family
