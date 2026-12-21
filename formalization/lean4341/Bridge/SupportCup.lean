import Bridge.SupportLift

/-!
# Vanishing of compact products against old global classes

A scalar compact boundary at the smaller support inflates to one
for every compatible representative at the larger support. Its new
local discrepancy factors through arithmetic degree and is closed.
Only the procyclic calculation is used to remove it.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

namespace ECPoints.Global.Support
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization ScalarRealization.Compact
open Function Module Representation ECPoints.Local.Unramified Procyclic
open scoped Topology

variable {k V Γ Ω S T : Type} [Field k] [AddCommGroup V] [Module k V]
  [Group Γ] [TopologicalSpace Γ] [Group Ω] [TopologicalSpace Ω]
  {A : Sites Γ T} [∀ v, TopologicalSpace (A.D v)]
  {π : Γ →* Ω} {μ : Representation k Ω V}
  (R : Support A π S) (G : Diagram R.sites μ (𝓝) (fun _ => 𝓝))
  (J : Diagram A (μ.comp π) (𝓝) (fun _ => 𝓝))
  {z : CompactZ2 G} {w : CompactZ2 J}

omit [TopologicalSpace Γ] in
theorem degree_eq {v : T} (D : Degree (A.inertia v) (A.fr v))
    {U : Type} (r : A.D v → U) (stable : ∀ g i, i ∈ A.inertia v → r (g*i) = r g)
    {g g' : A.D v} (e : D.d g = D.d g') : r g = r g' := by
  have hi : g⁻¹ * g' ∈ A.inertia v := by
    rw [← D.trivial,map_mul,map_inv,e,inv_mul_cancel]
  exact ((stable g _ hi).symm.trans (congrArg r (mul_inv_cancel_left _ _)))

variable [StarRing k] [TrivialStar k] {f : Translation.Form k V} {χ : Ω →* k}
  (sim : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)

omit [TrivialStar k] in
theorem discrepancy_factors (lift : Lift R G J z w) (x : placeCycles μ (𝓝))
    (a : Ω → Ω → k) (v : T) (hv : v ∉ Set.range R.old)
    (D : Degree (A.inertia v) (A.fr v)) :
    Factors₂ D.d (A.restrict₂ (fun g h => a (π g) (π h)) v -
      (table J f w (inflate π R.quotient.continuous x)).2 v) := by
  let r := π.comp (A.loc v)
  have hr : ∀ g i, i ∈ A.inertia v → r (g*i) = r g := by
    intro g i hi
    rw [map_mul,show r i = 1 from R.kill v hv i hi,mul_one]
  intro g g' h h' e e'
  change a (r g) (r h) - f.pair (loc J w.val v g) (μ (r g) (x.val (r h))) =
    a (r g') (r h') - f.pair (loc J w.val v g') (μ (r g') (x.val (r h')))
  rw [degree_eq D r hr e,degree_eq D r hr e',
    degree_eq D _ (lift.invariant v hv) e]

variable [Finite k] [∀ v, IsTopologicalGroup (A.D v)]
  [∀ v, CompactSpace (A.D v)] [∀ v, TotallyDisconnectedSpace (A.D v)]
  (deg : ∀ v ∉ Set.range R.old, Degree (A.inertia v) (A.fr v))
  (act : LC₁ (𝓝) (χ.comp π))

omit [TrivialStar k] in
include deg sim act in
theorem inflate_boundary (lift : Lift R G J z w) (x : placeCycles μ (𝓝))
    (h : table G f z x ∈ B R.sites χ (𝓝) (fun _ => 𝓝)) :
    table J f w (inflate π R.quotient.continuous x) ∈ B A (χ.comp π) (𝓝) (fun _ => 𝓝) := by
  obtain ⟨a,b,la,lb,hb⟩ := h
  let a' (g h : Γ) := a (π g) (π h)
  have la' : LC₂ (𝓝) a' := pull_lc la R.quotient.continuous
  let y := table J f w (inflate π R.quotient.continuous x)
  have hy : y ∈ Z A (χ.comp π) (𝓝) (fun _ => 𝓝) :=
    table_closed J (fun g => sim (π g)) w _
  have e : s2 (χ.comp π) a' = y.1 := by
    funext g h i
    have e' : d₂ χ a (π g) (π h) (π i) =
      f.pair (gl G z.val (π g) (π h)) (μ (π g * π h) (x.val (π i))) :=
      congrFun (congrFun (congrFun (congrArg Prod.fst hb) (π g)) (π h)) (π i)
    change d₂ (χ.comp π) a' g h i =
      f.pair (gl J w.val g h) (μ (π (g*h)) (x.val (π i)))
    rw [lift.global_eq,map_mul,← e']
    simp only [d₂,MonoidHom.comp_apply,a',map_mul]
  let d := RawFibre.cob A (χ.comp π) a' 0 - y
  have hd : d ∈ Z A (χ.comp π) (𝓝) (fun _ => 𝓝) := by
    apply Submodule.sub_mem _ _ hy
    exact boundaries_closed (χ.comp π) J.mul J.local_mul act J.loc
      ⟨a',0,la',fun v => (c1 k k (𝓝 : A.D v → Filter (A.D v))).zero_mem,rfl⟩
  have dh : d.1 = 0 := sub_eq_zero.mpr e
  have dd (v : T) : d.2 v = A.restrict₂ a' v - y.2 v := by
    funext g h
    simp [d,RawFibre.cob,s1]
  have exists_local (v : T) : ∃ c : A.D v → k, LC₁ (𝓝) c ∧
      s1 ((χ.comp π).comp (A.loc v)) c = d.2 v := by
    by_cases hv : v ∈ Set.range R.old
    · obtain ⟨s,rfl⟩ := hv
      refine ⟨b s,lb s,?_⟩
      rw [dd]
      funext g h
      have he := congrFun (congrFun (congrFun (congrArg Prod.snd hb) s) g) h
      change A.restrict₂ a' (R.old s) g h -
        s1 ((χ.comp π).comp (A.loc (R.old s))) (b s) g h =
        f.pair (loc G z.val s g)
          (μ (π (A.loc (R.old s) g)) (x.val (π (A.loc (R.old s) h)))) at he
      change _ = A.restrict₂ a' (R.old s) g h -
        f.pair (loc J w.val (R.old s) g)
          (μ (π (A.loc (R.old s) g)) (x.val (π (A.loc (R.old s) h))))
      rw [lift.old_eq,← he,sub_sub_cancel]
    have ac : LC₁ (𝓝) ((χ.comp π).comp (A.loc v)) :=
      fun g => (J.loc v g).eventually (act _)
    have dc : d₂ ((χ.comp π).comp (A.loc v)) (d.2 v) = 0 := by
      funext g h i
      rw [hd.2.2.2 v g h i,dh]
      rfl
    have fac : Factors₂ (deg v hv).d (d.2 v) := by
      rw [dd]
      exact discrepancy_factors R G J lift x a v hv (deg v hv)
    obtain ⟨c,hc,dc,_,_⟩ := (scalar_cycle ac (hd.2.1 v) dc).unramified (deg v hv) fac
    exact ⟨c,hc,dc⟩
  choose c hc dc using exists_local
  refine ⟨a',c,la',hc,Prod.ext e ?_⟩
  funext v
  change A.restrict₂ a' v - s1 ((χ.comp π).comp (A.loc v)) (c v) = y.2 v
  rw [dc,dd,sub_sub_cancel]

end ECPoints.Global.Support
#print axioms ECPoints.Global.Support.inflate_boundary
