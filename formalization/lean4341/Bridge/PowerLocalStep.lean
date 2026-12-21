import Bridge.PowerLocalComparison
import Bridge.SelmerHermite

/-!
# Changing one residual local condition

At a selected prime the old space uses the unramified condition. The
new space uses the geometric positive term at that same prime. The two
spaces have the same kernel of localization. This gives the exact
dimension formula before using the global pairing.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 200000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Global.NorthBridge
open Selmer ResidualRows Module Filter
open scoped Topology ECPoints.Tate Classical

section Linear
variable {k V W : Type*} [Field k] [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
  (r : V →ₗ[k] W) (S T : Submodule k V)

theorem localization_rank [FiniteDimensional k S] :
    finrank k (S.map r) + finrank k (S ⊓ LinearMap.ker r : Submodule k V) = finrank k S := by
  have e := (r.domRestrict S).finrank_range_add_finrank_ker
  have h : LinearMap.ker (r.domRestrict S) =
      (S ⊓ LinearMap.ker r : Submodule k V).comap S.subtype := by
    ext x
    exact ⟨fun hx => ⟨x.property,hx⟩,fun hx => hx.2⟩
  rw [LinearMap.range_domRestrict,h,
    (Submodule.comapSubtypeEquivOfLe (inf_le_left : S ⊓ LinearMap.ker r ≤ S)).finrank_eq] at e
  exact e

theorem dimension_balance [FiniteDimensional k S] [FiniteDimensional k T]
    (h : S ⊓ LinearMap.ker r = T ⊓ LinearMap.ker r) :
    finrank k S + finrank k (T.map r) = finrank k T + finrank k (S.map r) := by
  rw [← localization_rank r S,← localization_rank r T,h]
  omega

theorem zero_or_line [FiniteDimensional k W] (U : Submodule k W) (dim : finrank k U = 1)
    (le : S.map r ≤ U) :
    (∀ x ∈ S, r x = 0) ∧ finrank k (S.map r) = 0 ∨
      (∃ x ∈ S, r x ≠ 0) ∧ finrank k (S.map r) = 1 := by
  by_cases e : S.map r = ⊥
  · exact .inl ⟨fun x hx => (Submodule.eq_bot_iff _).mp e _ ⟨x,hx,rfl⟩,by rw [e,finrank_bot]⟩
  obtain ⟨_,⟨x,hx,rfl⟩,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
  have hi := Submodule.finrank_mono le
  have lo : 0 < finrank k (S.map r) := Module.finrank_pos_iff.mpr
    ⟨⟨⟨r x,⟨x,hx,rfl⟩⟩,0,fun he => hn (congrArg Subtype.val he)⟩⟩
  exact .inr ⟨⟨x,hx,hn⟩,by omega⟩

end Linear

namespace Presentation
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d : ℕ}
  {α : North.GQ →* Multiplicative (ZMod (p.val^(d+1)))}
  (D : Presentation E p d α) (K : Coef.Model p.val (p.val^(d+1)))
  (quiet : Set D.s) (hquiet : ∀ v ∈ quiet, Quiet E p v.val)
  (q : Nat.Primes) (hq : q ∈ MarkedData.active E p α)

local notation "k" => ZMod p
local notation "L" => D.conditions K quiet
local notation "r" => Curve.restrictAt E p q
local notation "U" => Curve.unramifiedAt E p q
local notation "G" => Higher.diagram E p d D.hp D.good K D.χ D.lc D.M quiet

abbrev current := withConditions E p (L)

/-- Impose an arbitrary condition at the chosen prime and leave every
other local condition fixed. -/
def atPrime (T : Submodule (ZMod p) (Curve.classesAt E p q)) :=
  withConditions E p (Function.update (L) q T)

abbrev previous := D.atPrime K quiet q (U)
abbrev relaxed := D.atPrime K quiet q ⊤

local notation "S" => D.previous K quiet q
local notation "T" => D.current K quiet
local notation "R" => D.relaxed K quiet q

theorem atPrime_iff (W : Submodule (ZMod p) (Curve.classesAt E p q)) (x : Curve.residualH1 E p) :
    x ∈ D.atPrime K quiet q W ↔ (r) x ∈ W ∧
      ∀ v, v ≠ q → Curve.restrictAt E p v x ∈ (L) v := by
  rw [atPrime,mem_withConditions]
  constructor
  · intro h
    refine ⟨?_,fun v hv => ?_⟩
    · simpa only [Function.update_self] using h q
    · simpa only [Function.update_of_ne hv] using h v
  · rintro ⟨hx,h⟩ v
    by_cases he : v = q
    · subst v
      rwa [Function.update_self]
    · rw [Function.update_of_ne he]
      exact h v he

theorem current_at : (T) = D.atPrime K quiet q ((L) q) := by
  unfold atPrime current
  rw [Function.update_eq_self]

theorem finite_change (W : Submodule (ZMod p) (Curve.classesAt E p q)) :
    Finite (D.atPrime K quiet q W) := by
  apply Curve.finite_subspace
  filter_upwards [D.finite.compl_mem_cofinite,eventually_cofinite_ne q] with v hv he
  intro x hx
  rw [← D.outside v K quiet hv]
  exact ((D.atPrime_iff K quiet q W x).mp hx).2 v he

theorem common_kernel :
    (S) ⊓ LinearMap.ker (r) = (T) ⊓ LinearMap.ker (r) := by
  rw [D.current_at K quiet q]
  ext x
  rw [Submodule.mem_inf,Submodule.mem_inf,LinearMap.mem_ker,
    atPrime_iff,atPrime_iff]
  exact ⟨fun h => ⟨⟨h.2.symm ▸ Submodule.zero_mem _,h.1.2⟩,h.2⟩,
    fun h => ⟨⟨h.2.symm ▸ Submodule.zero_mem _,h.1.2⟩,h.2⟩⟩

theorem previous_local : (S).map (r) ≤ (U) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ((D.atPrime_iff K quiet q _ x).mp hx).1

theorem current_local : (T).map (r) ≤ (L) q := by
  rintro _ ⟨x,hx,rfl⟩
  exact (mem_withConditions E p (L) x).mp hx q

theorem change_formula :
    finrank (ZMod p) (S) + finrank (ZMod p) ((T).map (r)) =
      finrank (ZMod p) (GlobalSelmer (G)) + finrank (ZMod p) ((S).map (r)) := by
  let : Finite (S) := D.finite_change K quiet q (U)
  let : Finite (T) := by rw [D.current_at K quiet q]; exact D.finite_change K quiet q _
  rw [D.residual_rank K quiet]
  exact dimension_balance (r) (S) (T) (D.common_kernel K quiet q)

variable (odd : 3 ≤ p.val) {j : ℕ} (card : Nat.card (inertiaImage p d α q) = p.val^j)
  (f : GLoc q) (hf : Froben q f)

include hquiet hq odd card hf in
theorem ineffective_unchanged (h : ¬ effective p q d K α j f) : (S) = (T) := by
  have e := (D.active_split q K quiet hquiet hq odd card f hf).2.mpr h
  rw [D.current_at K quiet q,e]

include hquiet hq in
theorem change_bound :
    finrank (ZMod p) (GlobalSelmer (G)) ≤ finrank (ZMod p) (S) + MarkedData.width E p q ∧
    finrank (ZMod p) (S) ≤ finrank (ZMod p) (GlobalSelmer (G)) + MarkedData.width E p q := by
  let := Curve.finite_at E p q
  have hn : q ≠ p := fun h => hq.1 (.inl h)
  have hg : Ramification.Good E q := by_contra fun h => hq.1 (.inr h)
  have h₁ : finrank (ZMod p) ((S).map (r)) ≤ MarkedData.width E p q :=
    (Submodule.finrank_mono (D.previous_local K quiet q)).trans_eq
      (Curve.unramified_good_frob E p q hn hg)
  have h₂ := (Submodule.finrank_mono (D.current_local K quiet q)).trans_eq
    (D.active_rank q K quiet hquiet hq)
  have h := D.change_formula K quiet q
  omega

end Presentation
end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.Presentation.change_formula
#print axioms ECPoints.PowerLocal.Presentation.ineffective_unchanged
#print axioms ECPoints.PowerLocal.Presentation.change_bound
