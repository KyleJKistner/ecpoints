import Bridge.CommonHistoryAdaptiveTest

/-!
# The arithmetic trial inputs are measurable on the strict prefix
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate


open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic
open CommonHistory
open scoped Topology

namespace PairSchedule

namespace Adaptive
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Replacement
open ECPoints.Global.Prime.Excision
open scoped Classical


variable {G Ω J : Type} [CommGroup G] [Fintype G] {p : Nat.Primes}
    {k d m l r : ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k}
    {ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))}
    (D : Data E χ ℓ m l r) (H : Stream G Ω J m l r) (hr : 0 < r)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (odd : 2 < p.val) (w : Target d m)


variable {x y : Ω} {n : ℕ}

omit [CommGroup G] [Fintype G] in
theorem Stream.lower {i : ℕ} (h : H.Agree n x y) (le : i ≤ n) : H.Agree i x y :=
  fun t ht => h t (ht.trans_le le)

theorem Data.same_remembers (q : Block w l) (f : Picks w q r) (a : Fin r)
    (h : H.Agree (spot w q a).val x y) :
    D.remembers H w x q f a = D.remembers H w y q f a := by
  unfold Data.remembers earlierPrimes
  congr 2
  apply Finset.image_congr
  intro i _
  exact congrArg Prod.fst (h _ (spot_before w (Finset.mem_filter.mp i.property).2 (f i) a))

theorem Data.same_chars (q : Block w l) (f : Picks w q r) (a : Fin r)
    (h : H.Agree (spot w q a).val x y) :
    D.chars H w x q f = D.chars H w y q f := by
  funext i
  have e := h (priorPlaces w q f i)
    (spot_before w (Finset.mem_filter.mp i.property).2 (f i) a)
  simp only [Data.chars,Function.comp_apply,Data.delta,e]

theorem Data.same_fires (q : Block w l) (f : Picks w q r) (a : Fin r)
    (h : H.Agree n x y) (ht : (spot w q a).val < n) :
    D.fires H b odd w x q f a = D.fires H b odd w y q f a := by
  have h' := H.lower h ht.le
  simp only [Data.fires,Stream.right,h _ ht,H.same h',
    D.same_remembers H w q f a h',D.same_chars H w q f a h']

theorem Data.same_pick (h : H.Agree n x y) (q : Block w l)
    (prior : ∀ a : Fin r, (spot w q a).val < n) :
    D.pick H hr b odd w x q = D.pick H hr b odd w y q := by
  induction q using (measure (trialOrder : Block w l → ℕ)).wf.induction with
  | h q ih =>
    have he : D.earlierPicks H hr b odd w x q = D.earlierPicks H hr b odd w y q := by
      funext i
      have lt := (Finset.mem_filter.mp i.property).2
      exact ih i.val lt (fun a =>
        (spot_before w lt a (⟨0,hr⟩ : Fin r)).trans (prior _))
    rw [D.pick_eq,D.pick_eq H hr b odd w y]
    apply congrArg (firstHit hr)
    funext a
    unfold Data.hits
    rw [he]
    exact D.same_fires H b odd w q _ a h (prior a)

theorem Data.same_previous (q : Block w l) (a : Fin r)
    (h : H.Agree (spot w q a).val x y) :
    D.earlierPicks H hr b odd w x q = D.earlierPicks H hr b odd w y q := by
  funext i
  exact D.same_pick H hr b odd w h i.val (fun c =>
    spot_before w (Finset.mem_filter.mp i.property).2 c a)

/-- The prefix is strict. Neither the current mark nor any later
mark is needed for either input to the arithmetic count. -/
theorem Data.strict (q : Block w l) (a : Fin r)
    (h : H.Agree (spot w q a).val x y) :
    D.past H hr b odd w x q a = D.past H hr b odd w y q a ∧
      D.signs H hr b odd w x q = D.signs H hr b odd w y q := by
  unfold Data.past Data.signs
  rw [D.same_previous H hr b odd w q a h]
  exact ⟨D.same_remembers H w q _ a h,D.same_chars H w q _ a h⟩

theorem Data.same_hit (q : Block w l) (a : Fin r)
    (h : H.Agree n x y) (ht : (spot w q a).val < n) :
    D.hits H hr b odd w x q a = D.hits H hr b odd w y q a := by
  unfold Data.hits
  rw [D.same_previous H hr b odd w q a (H.lower h ht.le)]
  exact D.same_fires H b odd w q _ a h ht

#print axioms Data.strict
#print axioms Data.same_hit

end Adaptive
end PairSchedule
end ECPoints.Conductor.HaarFinite
