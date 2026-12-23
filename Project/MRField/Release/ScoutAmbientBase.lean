import MRField.Release.ScoutAmbientReaders
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# One finite quotient for all level-two actions and the Tate line

Take a clopen neighbourhood fixing every element on the finite
second levels, then shrink to an open normal subgroup. This supplies
a common base before any labels or support are chosen.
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


open ECPoints.Global
variable (A p a l)

structure FixedBase (A : SAV.AbVar F) (p a l : ℕ) [Fact p.Prime] where
  group : Type
  [mul : Group group]
  [finite : Fintype group]
  π : SAV.GK F →* group
  onto : Surjective π
  lc : IsLocallyConstant π
  cycl : ∀ g ∈ π.ker, tateLine (Arch.number F) p ((Arch.group F) g) = 1
  second : ∀ N : Candidates A p a l, ∀ g ∈ π.ker, ∀ x ∈ level N.parameter 2,
    N.action.act (g,1) x = x

attribute [instance] FixedBase.mul FixedBase.finite

theorem fixed_base : Nonempty (FixedBase A p a l) := by
  let f := fun g : SAV.GK F => (tateLine B p (Arch.group F g),
    fun (N : Candidates A p a l) (x : level N.parameter 2) => (neutral N).action.act g x.val)
  have h : IsLocallyConstant f := by
    have line : IsLocallyConstant (tateLine B p) :=
      (IsLocallyConstant.iff_eventually_eq _).mpr (lc_tateLine B p)
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have hn (N : Candidates A p a l) : ∀ᶠ t in 𝓝 g, ∀ x : level N.parameter 2,
        (neutral N).action.act t x.val = (neutral N).action.act g x.val := by
      have := first_finite N
      have := LiftGap.finite_levels N.parameter 2
      exact eventually_all.mpr fun x =>
        (IsLocallyConstant.iff_eventually_eq _).mp ((neutral N).action.lc x.val) g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (line.comp_continuous (Arch.continuous_group F)) g,eventually_all.mpr hn] with t ht h'
    exact Prod.ext ht (funext fun N => funext (h' N))
  obtain ⟨U,hU⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (h.isClopen_fiber (f 1)) (show (1 : SAV.GK F) ∈ {t | f t = f 1} from rfl)
  let π := QuotientGroup.mk' U.toSubgroup
  have ker (g) (hg : g ∈ π.ker) : f g = f 1 :=
    hU ((QuotientGroup.eq_one_iff _).mp hg)
  have : DiscreteTopology (SAV.GK F ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
  have : Finite (SAV.GK F ⧸ U.toSubgroup) := finite_of_compact_of_discrete
  let _ := Fintype.ofFinite (SAV.GK F ⧸ U.toSubgroup)
  refine ⟨{ group := SAV.GK F ⧸ U.toSubgroup
            π := π
            onto := QuotientGroup.mk'_surjective _
            lc := (IsLocallyConstant.iff_continuous _).mpr QuotientGroup.continuous_mk
            cycl := ?_
            second := ?_ }⟩
  · intro g hg
    exact (congrArg Prod.fst (ker g hg)).trans (by simp [f])
  intro N g hg x hx
  have he := congrFun (congrFun (congrArg Prod.snd (ker g hg)) N) ⟨x,hx⟩
  change (neutral N).action.act g x = (neutral N).action.act 1 x at he
  rw [map_one] at he
  exact he

variable {A p a l}

theorem FixedBase.trivial (b : FixedBase A p a l) : TrivialOn N b.π := by
  intro g hg x hx
  have h₁ : x ∈ level N.parameter 1 := by rw [level.one]; exact hx
  exact b.second N g hg x (level.mono _ (by decide) h₁)

theorem FixedBase.local_hypotheses (b : FixedBase A p a l) (v : Marked)
    (split : ∀ g ∈ groupAt F v, b.π g = 1) :
    Transport.split_second N (groupAt F v) ∧
      ∀ g ∈ decompAt B v.2, tateLine B p g = 1 := by
  refine ⟨fun t ht => b.second N t (split t ht),fun g hg => ?_⟩
  simpa only [MulEquiv.apply_symm_apply] using b.cycl (back g) (split _ ⟨g,hg,rfl⟩)

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.FixedBase
#print axioms MRScout.Residual.Blocks.fixed_base
#print axioms MRScout.Residual.Blocks.FixedBase.trivial
#print axioms MRScout.Residual.Blocks.FixedBase.local_hypotheses
