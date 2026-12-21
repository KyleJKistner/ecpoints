import Bridge.PowerStageJump
import Bridge.PowerSingleCup

/-!
# An effective width-one step drops the dimension on nonzero localization

This direction does not use irreducibility or global Poitou–Tate.
Scalar reciprocity implies isotropy of the relaxed image. If the
previous classes detect the unramified line then the relaxed image is
exactly that line.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 205000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open ECPoints.Global.NorthBridge
open ECPoints.Local.Points
open Selmer Primitive ContinuousFibre ArithDual.Audit ResidualRows
open scoped Matrix Topology ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
open Module ECPoints.PrimePowerSwitch
open scoped Classical
variable (d : ℕ) (K : Coef.Model p.val (p.val^(d+1)))
  (α : North.GQ →* Multiplicative (ZMod (p.val^(d+1))))

local notation "W" => localSpace E p q d α
local notation "U" => Curve.unramifiedAt E p q
local notation "k" => ZMod p
local notation "A" => Higher.tupleSel E p d (decoded p d α)

open MarkedData
local notation "C" => Multiplicative (ZMod (p.val^(d+1)))
variable (lcα : IsLocallyConstant α) (odd : 3 ≤ p.val)
open Filter
variable (T : Set Nat.Primes)
local notation "r" => Curve.restrictAt E p q
local notation "X" => stage E p d α T
local notation "Y" => stage E p d α (insert q T)
local notation "F" => retainedEffective E p d α
local notation "H" => Curve.classesAt E p q
local notation "V" => Curve.residualH1 E p
local notation "D" => omitAt E p q d α T
local notation "I" => openImage E p q d α T
local notation "P" => Curve.localPairing E p q (coordinates p)

include odd lcα in
theorem open_outside (M : Presentation E p d α) (hq : q ∈ M.s) :
    (D) ≤ unramifiedOutside E p M.s := by
  intro x hx
  apply (outside_iff E p x).mpr
  intro v hv
  have he : v ≠ q := fun h => hv (h.symm ▸ hq)
  have hb : ¬ bad E p v := fun h =>
    h.elim (fun h => hv (h.symm ▸ M.hp)) (fun h => h (M.good v hv))
  rw [← stage_inactive E p v d α lcα odd T hb (fun h => hv (M.site v h.1.1).property)]
  exact (mem_omitAt E p q d α T x).mp hx v he

include odd lcα in
theorem open_iso (hp : p ∉ T) (hq : q ∈ active E p α) :
    ∀ x ∈ (I), ∀ y ∈ (I), (P) x y = 0 := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  obtain ⟨M⟩ := exists_presentation E p d α odd lcα
  let := M.finite.fintype
  let w := M.site q hq
  have le := open_outside E p q d α lcα odd T M w.property
  refine single_vanish E p (allowed_good E p M.hp M.good) M.hp M.M odd w x y (le hx) (le hy) ?_
  intro v hv
  have hn : v.val ≠ q := fun e => hv (Subtype.ext e)
  exact (stage_perp E p v.val d α lcα odd T hp _).mp
    ((mem_omitAt E p q d α T x).mp hx v.val hn) _ ((mem_omitAt E p q d α T y).mp hy v.val hn)


include odd lcα in
theorem nonzero_line (hp : p ∉ T) (hq : q ∈ active E p α)
    (hw : width E p q = 1) (hn : ∃ x ∈ (Y), (r) x ≠ 0) :
    (I) = (U) := by
  let := Curve.finite_at E p q
  have away₀ : q ≠ p := fun e => hq.1 (.inl e)
  have hg : Ramification.Good E q := by_contra fun hn => hq.1 (.inr hn)
  have dimU : finrank (k) (U) = 1 :=
    (Curve.unramified_good_frob E p q away₀ hg).trans hw
  obtain ⟨x,hx,ne⟩ := hn
  obtain ⟨hx',he⟩ := (stage_old_iff E p q d α T x).mp hx
  have sub : (U) ≤ (I) := line_le _ _ dimU he ⟨x,hx',rfl⟩ ne
  have iso := open_iso E p q d α lcα odd T hp hq
  refine le_antisymm ?_ sub
  intro y hy
  exact (Curve.unramified_perp E p q (coordinates p) odd (Ne.symm away₀) y).mpr
    (fun z hz => iso y hy z (sub hz))

include odd lcα in
theorem stage_drop (hp : p ∉ T) (ht : q ∉ T) (hq : q ∈ (F))
    (hw : width E p q = 1) (hn : ∃ x ∈ (Y), (r) x ≠ 0) :
    finrank (k) (Y) = finrank (k) (X) + 1 := by
  have e := nonzero_line E p q d α lcα odd T hp hq.1 hw hn
  have hu : SelfPerp E p q (U) := Curve.unramified_perp E p q (coordinates p)
    odd (fun e => hq.1.1 (.inl e.symm))
  have h := jump_of_perp E p q d α lcα odd T ht hq hw (by rw [e]; exact hu)
  obtain ⟨x,hx,ne⟩ := hn
  exact (h.resolve_left (fun h => ne (h.1 x hx))).2

include odd lcα in
theorem stage_upper (ht : q ∉ T) (hq : q ∈ active E p α) :
    finrank (k) (X) ≤ finrank (k) (Y) + width E p q := by
  let := Curve.finite_at E p q
  have h := stage_balance E p q d α lcα odd T
  have he : (X).map (r) ≤ (W) := by rw [new_image E p q d α T ht]; exact inf_le_right
  have hb := (Submodule.finrank_mono he).trans_eq (intrinsic_width E p q d α odd lcα hq)
  omega

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.open_iso
#print axioms ECPoints.PowerLocal.stage_drop
#print axioms ECPoints.PowerLocal.stage_upper
