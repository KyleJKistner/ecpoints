import MRField.Release.Selmer.WeilLocalTransfer
import Mathlib.Algebra.Field.ZMod
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Restriction detects scalar classes across a prime-to-p quotient

Apply the archive's transfer of continuous primitives to the actual
subgroup topology. The quotient map need not be onto. It suffices to
bound the order of the ambient finite group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ECPoints.Global
open Selmer Selmer.Bar Selmer.Primitive Selmer.ContinuousFibre
open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem mul_nhds : MulCont (𝓝 : G → Filter G) := by
  intro g h U hU
  have hpre := (continuous_mul.tendsto (g,h)) hU
  rw [nhds_prod_eq] at hpre
  obtain ⟨P,hP,Q,hQ,sub⟩ := Filter.mem_prod_iff.mp hpre
  exact ⟨P,hP,Q,hQ,fun a ha b hb => sub (show (a,b) ∈ P ×ˢ Q from ⟨ha,hb⟩)⟩

private theorem transfer_surj {p : ℕ} [Fact p.Prime]
    {I : Type} [Group I] [Finite I] (q : G →* I)
    (onto : Function.Surjective q) (hq : LC₁ (𝓝) q) (hp : ¬p ∣ Nat.card I)
    {ψ : G →* ZMod p} {c : G → G → ZMod p} (hc : LC₂ (𝓝) c)
    (closed : s2 ψ c = 0) {b : q.ker → ZMod p} (hb : LC₁ (𝓝) b)
    (eq : s1 (ψ.comp q.ker.subtype) b = fun g h => c g.val h.val) :
    ∃ a, LC₁ (𝓝) a ∧ s1 ψ a = c := by
  let B : WeilLocal.Base (1 : ℤ) (1 : G →* ℤ) (𝓝) :=
    ⟨mul_nhds,pure_le_nhds,fun _ _ => Eventually.of_forall fun _ => ⟨0,by simp⟩⟩
  let : Fintype I := Fintype.ofFinite _
  have hd : LC₁ (WeilLocal.induced (𝓝) q.ker) b := by
    intro g
    have ht : 𝓝 g = WeilLocal.induced (𝓝) q.ker g := nhds_induced _ _
    rw [← ht]
    exact hb g
  obtain ⟨a,ha,he⟩ := WeilLocal.transfer B _ (WeilLocal.move_lc _ onto hq)
    hc closed (b := b) hd eq
  have ne : (Fintype.card I : ZMod p) ≠ 0 := by
    exact fun e => hp (by rw [Nat.card_eq_fintype_card]; exact (ZMod.natCast_eq_zero_iff _ _).mp e)
  refine ⟨fun g => (Fintype.card I : ZMod p)⁻¹ * a g,
    fun g => (ha g).mono fun _ hx => congrArg (_ * ·) hx,?_⟩
  funext g h
  have hh := congrFun (congrFun he g) h
  change ψ g * a h - a (g*h) + a g = (Fintype.card I : ZMod p) * c g h at hh
  simp only [s1]
  rw [mul_left_comm (ψ g),← mul_sub,← mul_add,hh,inv_mul_cancel_left₀ ne]


theorem transfer_prime_to {p : ℕ} [Fact p.Prime]
    {I : Type} [Group I] [Finite I] (q : G →* I)
    (hq : LC₁ (𝓝) q) (hp : ¬p ∣ Nat.card I)
    {ψ : G →* ZMod p} {c : G → G → ZMod p} (hc : LC₂ (𝓝) c)
    (closed : s2 ψ c = 0) {b : q.ker → ZMod p} (hb : LC₁ (𝓝) b)
    (eq : s1 (ψ.comp q.ker.subtype) b = fun g h => c g.val h.val) :
    ∃ a, LC₁ (𝓝) a ∧ s1 ψ a = c := by
  have hq' : LC₁ (𝓝) q.rangeRestrict :=
    fun g => (hq g).mono fun _ he => Subtype.ext he
  have tr (b : q.rangeRestrict.ker → ZMod p) := transfer_surj q.rangeRestrict q.rangeRestrict_surjective hq'
    (fun h => hp (h.trans q.range.card_subgroup_dvd_card)) hc closed (b := b)
  rw [MonoidHom.ker_rangeRestrict] at tr
  exact tr b hb eq

end ECPoints.Global

#print axioms ECPoints.Global.transfer_prime_to
