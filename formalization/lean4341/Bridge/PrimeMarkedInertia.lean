import Bridge.PrimeMarkedField
import Bridge.PrimeMarkedSite

/-!
# The full inertia kernel on reductions

For the converse, testing all integral elements of the finite recording
field includes its global algebraic integers. The OAI finite-level
inertia comparison therefore identifies a lift in absolute inertia.
The proof works on the original recording, before adjoining the local
degree digit.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}


open ECPoints.Global.NorthBridge Selmer.KummerAction
open Selmer.CochainLift Selmer.ActionSwitch
variable {Γ F : Type} [Field F] [Group Γ]
  {π : GKS (supQ s) →* Γ} {D : Roots (ZMod p) F} {L : Γ →* (F →+* F)}

open NumberField
namespace FieldModel
variable {q : Nat.Primes}

section Comparison
variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : Bottom ≤ K)
  [(GKrel Bottom K).Normal] (i : qbar →+* Qpbar q)

theorem residue_inertia (g : GQp q)
    (hg : ∀ x : K, ‖i (inclAlg K x)‖ ≤ 1 →
      North.small q (g (i (inclAlg K x))) = North.small q (i (inclAlg K x))) :
    letI := incAlg hK
    ∃ a ∈ North.inertia q, restrictRel hK (atQ q i g) = restrictRel hK (atQ q i a) := by
  let := incAlg hK
  have : IsGalois Bottom K := galoisRel hK
  have hin : restrictRel hK (atQ q i g) ∈ (finPlace K i).asIdeal.inertia Gal(K/Bottom) := by
    intro x
    change _ ∈ (finPlace K i).asIdeal
    rw [← FinPlace.abv_lt_one_iff,abv_finPlace]
    change ‖i (inclAlg K (restrictRel hK (atQ q i g) (x:K) - (x:K)))‖ < 1
    have hx : ‖i (inclAlg K (x:K))‖ ≤ 1 :=
      (abv_finPlace K i (x:K)).symm.trans_le ((finPlace K i).abv_le_one x)
    have hy := (North.norm_gloc g (i (inclAlg K (x:K)))).trans_le hx
    rw [map_sub (inclAlg K),inclAlg_restrictRel,map_sub i]
    change ‖i (resQ i g (inclAlg K (x:K))) - i (inclAlg K (x:K))‖ < 1
    rw [resQ_apply]
    exact (North.small_eq_iff q hy hx).mp (hg x hx)
  rw [← map_restrictRel_inertiaAt hK i] at hin
  obtain ⟨b,⟨a,ha,rfl⟩,he⟩ := hin
  refine ⟨a.val,?_,he.symm⟩
  rw [Curve.local_inertia_eq]
  exact ha

end Comparison

namespace Model
variable (B : Model π) (mu : ∀ g : GQ, π (Detection.pi s g) = 1 →
  g (tateRoot p.val) = tateRoot p.val)
  (e : Embeddings) (M : Marks s) (lπ : LC₁ (𝓝) π)
local notation "A" => quotientSites e M π
local notation "Y" => realization B mu

include B in
theorem inertia_kernel (v : s) (g : GQp v.val)
    (hg : ∀ x : B.K, ‖e v.val (inclAlg B.K x)‖ ≤ 1 →
      North.small v.val (g (e v.val (inclAlg B.K x))) =
        North.small v.val (e v.val (inclAlg B.K x))) :
    decompositionMap e π v g ∈ (A).inertia v := by
  let := incAlg B.le_field
  obtain ⟨a,ha,he⟩ := residue_inertia B.le_field _ g hg
  refine Subgroup.mem_map.mpr ⟨a,ha,Subtype.ext ?_⟩
  rw [← MonoidHom.div_mem_ker_iff,ker_restrictRel,B.eq,MonoidHom.div_mem_ker_iff] at he
  exact he.symm

theorem integral (v : s) (split : p.val ∣ v.val.val - 1) :
    KummerAction.Integral ((Y).site e M lπ v split) where
  stable g x := (Y).stable e M v g _ x.property
  kernel g h := by
    obtain ⟨a,rfl⟩ := MonoidHom.rangeRestrict_surjective (π.comp (loc e s v.val)) g
    apply B.inertia_kernel e M v a
    intro x hx
    have hy := (Y).stable e M v (decompositionMap e π v a) x hx
    have hz := h ⟨x,hx⟩ ⟨_,hy⟩ rfl
    exact (congrArg (North.small v.val) ((Y).local_action e v a x).symm).trans hz

include B in
theorem restriction_faithful (v : s) :
    Injective (KummerAction.restriction B.action (A) v) :=
  fun _ _ h => Subtype.ext (Subtype.ext (B.faithful h))

end Model
end FieldModel
end ECPoints.Global.Prime.Excision.Marked

#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Model.integral
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Model.restriction_faithful
