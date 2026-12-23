import MRField.Release.ScoutAmbientSite
import MRField.IndependentChoices

/-!
# No additional separation hypotheses on a product of choices

The host's injectivity on underlying places gives both distinctness
of the old sites and freshness of an updated live coordinate. Split
data concern just that coordinate's decomposition and inertia groups.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
namespace MRScout.Residual.Blocks
open OAI.NumberTheory.Transcendence Arith Arith.Local
open MRField MRField.Ambient MRField.Isogeny MRField.Orbit MRField.Change
open Module Function Filter Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {A : SAV.AbVar F}
    {p a l : ℕ} [hp : Fact p.Prime] (N : Candidates A p a l)
    (H : Block N)
local notation "k" => ZMod p
local notation "B" => Arch.number F
local notation "back" => MulEquiv.symm (Arch.group F)


attribute [local instance] vector
open MRChecks MRChecks.ScalarRows MRChecks.EvaluationLists MRField.Detection
open MRChecks.Quotas Finset
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (R : Choices N X) (u : Finset I) (j : I) (x : ∀ i, X i)

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem separated : Set.InjOn (MRField.Ambient.site F) (R.sites u x) := by
  intro v hv w hw h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  obtain ⟨t,_,rfl⟩ := mem_image.mp hw
  exact congrArg (R.mark x) (R.distinct x h)

def realizes (y : X j) (g : SAV.GK F) : Prop :=
  let v := R.place j y
  let η := R.θ (update x j y)
  g ∈ groupAt F v ∧
  (R.split j = true →
    Transport.split_second N (groupAt F v) ∧ Good A p v.1 ∧
    (∀ t ∈ decompAt B v.2, ECPoints.Global.tateLine B p t = 1) ∧
    ∃ σ : localGal B v.2, IsGeoFrob σ.val (resCard B v.2) ∧ g = back (resK B v.2 σ⁻¹) ∧
    ∃ i : localGal B v.2, i.val ∈ inertia v.1.val ∧
      η v (back (resK B v.2 i)) = (generator (p^(a+1)))⁻¹)

theorem new_choice (hj : j ∉ u) (live : R.live j) (y : X j) (g : SAV.GK F)
    (site_data : realizes N R j x y g) :
    geometric N (R.sites u x) (R.θ (update x j y)) (R.place j y) (R.split j) g := by
  refine ⟨site_data.1,fun split => ?_⟩
  obtain ⟨fixed,hv,cyc,more⟩ := site_data.2 split
  let z := update x j y
  have key : R.mark z j = R.place j y := by simp only [Choices.mark,z,update_self]
  refine ⟨fixed,?_,?_,hv,cyc,more⟩
  · rw [← R.held u j hj x y]
    intro hm
    obtain ⟨i,hi,e⟩ := mem_image.mp hm
    have eq : i = j := R.distinct z (congrArg (MRField.Ambient.site F) (e.trans key.symm))
    subst i
    exact (mem_union.mp hi).elim (fun h => R.disjoint j h live) (fun h => hj (mem_filter.mp h).1)
  · have eq : R.sites (insert j u) z = insert (R.place j y) (R.sites u x) := by
      change R.board.s (insert j u) z = _
      rw [R.board.adding u j hj live]
      change insert (R.mark z j) (R.sites u (update x j y)) = _
      rw [key,R.held u j hj]
    rw [← eq]
    exact separated N R _ _

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.separated
#print axioms MRScout.Residual.Blocks.realizes
#print axioms MRScout.Residual.Blocks.new_choice
