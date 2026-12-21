import Bridge.OrdinaryStabilizer

/-!
# Ordinary H² injectivity via the scalar field

The OAI Shapiro homotopy adjusts a local primitive before evaluation
on a stabilizer. This avoids a separate conjugation convention.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8100

namespace ECPoints.Global.PermutationTest
open OAI.NumberTheory.Transcendence Arith Modularity.Def Modularity.Def.LocalEP
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail
open Function Module Representation
open scoped Topology
attribute [local instance] factInterp

variable {Γ X S : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [MulAction Γ X] [Finite X] {U : Subgroup Γ}
  {A : Sites Γ S} [∀ v, TopologicalSpace (A.D v)]
  (o : Orbit U X) {p : Nat.Primes}
local notation "k" => ZMod p
local notation "μ" => scalar p Γ
local notation "ν" => permute μ X

variable (G : Diagram A (permute (scalar p Γ) X) (𝓝) (fun _ => 𝓝))

theorem exactAt_shapiro (z : LocalCoh.Z2 ν) (v : S) (x : X)
    (hc : Continuous (A.loc v))
    (b : A.D v → X → k) (hb : IsLocallyConstant b)
    (db : LocalCoh.d ((ν).comp (A.loc v)) b =
      fun g h => z.val (A.loc v g) (A.loc v h)) :
    ExactAt (theta A o v x) (o.shz μ z) := by
  let c (g : stab A v x) := b g.val x + o.J z (A.loc v g.val) x
  have lc : IsLocallyConstant c :=
    ((hb.comp_continuous continuous_subtype_val).comp (· x)).add
      (((o.lc_J z).comp_continuous (hc.comp continuous_subtype_val)).comp (· x))
  refine ⟨c,lc,fun g h => ?_⟩
  have adj := congrFun (congrFun (congrFun (o.homotopy z)
    (A.loc v g.val)) (A.loc v h.val)) x
  simp only [Orbit.lift2,Pi.add_apply,LocalCoh.d_apply,Pi.sub_apply,permute_apply,
    stable A v x g] at adj
  have e := congrFun (congrFun (congrFun db g.val) h.val) x
  simp only [LocalCoh.d_apply,Pi.add_apply,Pi.sub_apply,MonoidHom.comp_apply,
    permute_apply,stable A v x g] at e
  change b h.val x + o.J z (A.loc v h.val) x -
    (b (g.val*h.val) x + o.J z (A.loc v (g.val*h.val)) x) +
    (b g.val x + o.J z (A.loc v g.val) x) =
    (o.shz μ z).val (o.r (A.loc v g.val) x) (o.r (A.loc v h.val) x)
  simp only [scalar,trivial_apply] at e adj
  rw [map_mul,adj,← e]
  abel

open ContinuousTail.Extension in
theorem restriction_injective (two : ScalarTwo A o p) :
    Injective (ContinuousTail.restrictionH2 G) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨c,rfl⟩ := ArithDual.cls_surjective (globalD G 1) (globalD G 2) a
  let z := Local.Tail.cycles G.mul G.act c
  apply (Local.Tail.kills G.mul G.act c).mpr
  apply o.inj_sh
  rw [map_zero,o.sh_cls]
  apply two
  intro v x
  let y : LinearMap.ker (localD G v 2) := ⟨Extension.res G v 2 c.val,by
    rw [LinearMap.mem_ker,← res_comm,LinearMap.mem_ker.mp c.property,map_zero]⟩
  have h : ArithDual.cls (localD G v 1) (localD G v 2) y = 0 := congrFun ha v
  obtain ⟨b,hb,db⟩ := (LocalCoh.cls_eq_zero _).mp
    ((Local.Tail.kills (G.local_mul v) (G.action v) y).mp h)
  exact exactAt_shapiro o z v x (continuous_iff_continuousAt.mpr (G.loc v)) b hb db

end ECPoints.Global.PermutationTest

#print axioms ECPoints.Global.PermutationTest.restriction_injective
