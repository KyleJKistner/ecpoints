import Bridge.NorthAny
import Bridge.NorthMarkedFields

/-!
# The retained profile of an arbitrary signed arithmetic family

The active places are exactly the ramified good places away from
the coefficient prime having positive residual Frobenius width.
All old bad places and the coefficient prime are always retained.
The profile comparison imposes no reduction or unramifiedness
condition on a retained local character.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate
open Additive Selmer.Primitive
open Selmer Selmer.SwitchRing.Frame.Arithmetic
open MarkedData
open scoped Fin.CommRing

namespace PrimeSwitch
variable (p : Nat.Primes) (α : Additive North.GQ →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => α (ofMul g)))

def encode : North.GQ →* Multiplicative (ZMod p) :=
  MonoidHom.toAdditiveLeft.symm ((ZMod.finEquiv p).toAddMonoidHom.comp α)

def level : North.GQ →* Multiplicative (ZMod (p.val ^ (0+1))) :=
  (MarkedData.levelEquiv p).toMonoidHom.comp (encode p α)

lemma encode_one (g : North.GQ) : encode p α g = 1 ↔ α (ofMul g) = 0 := by
  change Multiplicative.ofAdd (ZMod.finEquiv p (α (ofMul g))) = Multiplicative.ofAdd 0 ↔ _
  rw [Multiplicative.ofAdd.injective.eq_iff,map_eq_zero_iff _ (ZMod.finEquiv p).injective]

lemma level_one (g : North.GQ) : level p α g = 1 ↔ α (ofMul g) = 0 :=
  (map_eq_one_iff (MarkedData.levelEquiv p) (MarkedData.levelEquiv p).injective).trans
    (encode_one p α g)

include lc in
lemma encode_lc : IsLocallyConstant (encode p α) :=
  ((IsLocallyConstant.iff_eventually_eq _).mpr lc).comp
    (fun y => Multiplicative.ofAdd (ZMod.finEquiv p y))

include lc in
lemma level_lc : IsLocallyConstant (level p α) :=
  (encode_lc p α lc).comp (MarkedData.levelEquiv p)

lemma ramified_iff (q : Nat.Primes) : ramified q (level p α) ↔
    ∃ j ∈ North.inertia q, α (ofMul (North.loc q j)) ≠ 0 :=
  exists_congr fun j => and_congr_right fun _ => not_congr (level_one p α (North.loc q j))

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

def retained : Set Nat.Primes := active E p (level p α) ∪ {q | bad E p q}

def sites : Set Nat.Primes := {q | bad E p q ∨ ramified q (level p α)}

lemma retained_le : retained p α E ⊆ sites p α E := by
  rintro q (h|h)
  · exact Or.inr h.2.1
  · exact Or.inl h

lemma bad_retained {q : Nat.Primes} (h : bad E p q) : q ∈ retained p α E := Or.inr h

lemma p_mem : p ∈ retained p α E := bad_retained p α E (Or.inl rfl)

lemma quiet_out {q : Nat.Primes} (h : Quiet E p q) : q ∉ retained p α E := by
  rintro (ha | he)
  · exact (quiet_width E p h).not_gt ha.2.2
  · exact he.elim h.away fun hn => hn h.good

lemma quiet_of_width {q : Nat.Primes} (away : q ≠ p) (good : Ramification.Good E q)
    (hw : width E p q = 0) : Quiet E p q := by
  have he := Submodule.finrank_eq_zero.mp hw
  refine ⟨away,good,fun x hx => LinearMap.ker_eq_bot'.mp he x ?_⟩
  exact sub_eq_zero.mpr hx

lemma quiet_of_out {q : Nat.Primes} (hs : q ∈ sites p α E) (ho : q ∉ retained p α E) :
    Quiet E p q := by
  have hn : ¬ bad E p q := fun h => ho (bad_retained p α E h)
  exact quiet_of_width p E (fun h => hn (Or.inl h)) (by_contra fun h => hn (Or.inr h))
    (Nat.eq_zero_of_not_pos (fun h => ho (Or.inl ⟨hn,hs.resolve_left hn,h⟩)))

include lc in
lemma sites_finite : (sites p α E).Finite := by
  have hf : {q | ¬Ramification.Good E q}.Finite := eventually_cofinite.mp (good_cofinite E)
  have hr := eventually_cofinite.mp (unramified_eventually _ (level_lc p α lc))
  refine ((hf.insert p).union hr).subset ?_
  rintro q ((hq|hq)|⟨j,hj,hne⟩)
  · exact Or.inl (Or.inl hq)
  · exact Or.inl (Or.inr hq)
  · exact Or.inr (fun h => hne (h j hj))

include lc in
lemma retained_finite : (retained p α E).Finite :=
  (sites_finite p α lc E).subset (retained_le p α E)

end PrimeSwitch


namespace SwitchInput
open PrimeSwitch
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {ι : Type} [Fintype ι] (D : SwitchInput E p ι) (e : ι → Fin p.val)

local notation "β" => specializations E p D e
local notation "α" => Signed.absolute p D.χ

theorem same_on_nonquiet (v : D.s) (hv : v ∉ D.quiet) (j : North.GLoc v.val) :
    (β) (ofMul (North.loc v.val j)) = (α) (ofMul (North.loc v.val j)) := by
  rw [loc_specialization,total_apply]
  have he := (unchanged D.ψ _).mp (D.fixed v hv j)
  simp only [he,mul_zero,Finset.sum_const_zero,add_zero]
  exact congrArg (fun g => D.χ (ofMul g)) (loc_square D.s v.val j).symm

theorem absolute_on_nonquiet (v : D.s) (hv : v ∉ D.quiet) :
    (level p (β)).comp (North.loc v.val) = (level p (α)).comp (North.loc v.val) :=
  MonoidHom.ext fun j => congrArg (fun x => MarkedData.levelEquiv p
    (Multiplicative.ofAdd (ZMod.finEquiv p x))) (same_on_nonquiet E p D e v hv j)

omit [Fintype ι] in
theorem bad_site (q : Nat.Primes) (hq : bad E p q) : q ∈ D.s := by
  rcases hq with rfl|h
  · exact D.hp
  · exact by_contra fun hn => h (D.good q hn)

theorem match_bad (q : Nat.Primes) (hq : bad E p q) :
    (level p (β)).comp (North.loc q) = (level p (α)).comp (North.loc q) :=
  absolute_on_nonquiet E p D e ⟨q,bad_site E p D q hq⟩
    (fun h => quiet_out p (α) E (D.hquiet _ h) (Or.inr hq))

theorem match_p :
    (level p (β)).comp (North.loc p) = (level p (α)).comp (North.loc p) :=
  match_bad E p D e p (Or.inl rfl)

omit [Fintype ι] in
lemma active_site (χ : Additive (GKS (supQ D.s)) →+ Fin p.val) {q : Nat.Primes}
    (h : q ∈ active E p (level p (Signed.absolute p χ))) :
    ∃ hq : q ∈ D.s, (⟨q,hq⟩ : D.s) ∉ D.quiet := by
  have hq : q ∈ D.s := by
    obtain ⟨j,hj,hn⟩ := (ramified_iff p _ q).mp h.2.1
    by_contra ho
    apply hn
    change χ (ofMul (π D.s (North.loc q j))) = 0
    rw [π_inertia _ ho j hj,ofMul_one,map_zero]
  exact ⟨hq,fun hv => quiet_out p (Signed.absolute p χ) E (D.hquiet _ hv) (Or.inl h)⟩

theorem match_active :
    active E p (level p (β)) = active E p (level p (α)) := by
  ext q
  have same (hq : q ∈ D.s) (hv : (⟨q,hq⟩ : D.s) ∉ D.quiet) :
      ramified q (level p (β)) ↔ ramified q (level p (α)) := by
    unfold ramified
    rw [absolute_on_nonquiet E p D e ⟨q,hq⟩ hv]
  constructor
  · intro h
    obtain ⟨hq,hv⟩ := active_site E p D _ h
    exact ⟨h.1,(same hq hv).mp h.2.1,h.2.2⟩
  · intro h
    obtain ⟨hq,hv⟩ := active_site E p D _ h
    exact ⟨h.1,(same hq hv).mpr h.2.1,h.2.2⟩

theorem match_retained (q : Nat.Primes) (hq : q ∈ PrimeSwitch.retained p (α) E) :
    (level p (β)).comp (North.loc q) = (level p (α)).comp (North.loc q) := by
  rcases hq with h | h
  · obtain ⟨hq,hv⟩ := active_site E p D _ h
    exact absolute_on_nonquiet E p D e ⟨q,hq⟩ hv
  · exact match_bad E p D e q h

/-- Supply the ordinary profile constructor as mk. -/
theorem match_profile {A : Sort*}
    (mk : Package E p (Multiplicative (ZMod (p.val ^ (0+1)))) A) :
    profile E p mk (level p (β)) = profile E p mk (level p (α)) := by
  apply same_profile _ _ _ (match_active E p D e)
  intro q hq
  rw [match_active] at hq
  exact match_retained E p D e q hq

end SwitchInput
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.SwitchInput.match_p
#print axioms ECPoints.Global.NorthBridge.SwitchInput.match_bad
#print axioms ECPoints.Global.NorthBridge.SwitchInput.match_profile
