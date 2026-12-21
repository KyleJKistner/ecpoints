import Bridge.NorthSwitchInput
import Bridge.NorthTwisted

/-!
# All specializations have exactly the same residual Selmer subgroup

Equality here holds inside one absolute H¹. This also compares the
family to the prescribed initial character on the old support.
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

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {ι : Type} [Fintype ι] (D : SwitchInput E p ι) (odd : 2 < p.val)
  {t : Set Nat.Primes} (ht : t ⊆ D.s)
  (χ : Additive (GKS (supQ t)) →+ Fin p.val)
  (hc : LC₁ (𝓝) (fun g => χ (ofMul g)))


open ECPoints.PadicChart

omit [Fintype ι] in
include ht odd hc in
theorem transfer (β : Additive (GKS (supQ D.s)) →+ Fin p.val)
    (hb : LC₁ (𝓝) (fun g => β (ofMul g)))
    (matchAt : ∀ v ∉ D.quiet, ∀ g, β (ofMul ((Prime.sites point D.M).loc v g)) =
      χ (ofMul (Prime.loc point t v.val g))) :
    tupleSel E p (Signed.absolute p β) = tupleSel E p (Signed.absolute p χ) := by
  rw [tupleSel_eq,tupleSel_eq]
  have hh : localTest E p β = localTest E p χ := by
    funext q
    by_cases h : q ∈ D.s
    · let v : D.s := ⟨q,h⟩
      by_cases hq : v ∈ D.quiet
      · have : Subsingleton (classesAt E p q) := quiet_classes E p odd (D.hquiet v hq)
        exact Subsingleton.elim _ _
      · have e : localChar p β q = localChar p χ q :=
          AddMonoidHom.ext fun j => matchAt v hq j.toMul
        unfold localTest
        rw [e]
    · rw [outside_test E p D.hp D.good β hb q h]
      exact (Twist.good_unramified E p q (localChar p χ q) (localChar_lc p χ hc q)
        (fun e => h (e.symm ▸ D.hp)) (D.good q h)
        (outside_character p χ q fun u => h (ht u))).symm
  rw [hh]

theorem total_cont (e : ι → Fin p.val) :
    LC₁ (𝓝) (fun g => total D.χ D.ψ e (ofMul g)) := by
  intro g
  have h : ∀ᶠ x in 𝓝 g, ∀ i, D.ψ i (ofMul x) = D.ψ i (ofMul g) :=
    eventually_all.mpr (fun i => D.lcψ i g)
  filter_upwards [h,D.lc g] with x hx he
  rw [total_apply,total_apply,he]
  exact congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => congrArg (e i * ·) (hx i)))


include odd in
theorem constant_residual (e : ι → Fin p.val) :
    tupleSel E p (Signed.absolute p (total D.χ D.ψ e)) = tupleSel E p (Signed.absolute p D.χ) := by
  refine transfer E p D odd (Set.Subset.refl _) D.χ D.lc _ (total_cont E p D e) ?_
  intro v hv g
  rw [total_apply]
  have he := (unchanged D.ψ _).mp (D.fixed v hv g)
  simp only [he,mul_zero,Finset.sum_const_zero,add_zero]

include odd ht hc in
theorem old_residual (ext : Extends E p χ D) :
    tupleSel E p (Signed.absolute p D.χ) = tupleSel E p (Signed.absolute p χ) :=
  transfer E p D odd ht χ hc D.χ D.lc (ext.baseline E p χ)

end ECPoints.Global.NorthBridge.SwitchInput

#print axioms ECPoints.Global.NorthBridge.SwitchInput.constant_residual
#print axioms ECPoints.Global.NorthBridge.SwitchInput.old_residual
