import Bridge.SupportCup
import Bridge.SupportReciprocity

/-!
# Comparing the two compact traces without scalar localization exactness

Use a global primitive only at the smaller support. The convention
here is restriction minus local cochain. Consequently the trace is
the negative of the corresponding sum of local invariants.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500

namespace ECPoints.Global.Support
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization ScalarRealization.Compact
open Function Module Representation ECPoints.Local.Unramified Procyclic
open scoped Topology

variable {k V Γ Ω S T : Type} [Field k] [AddCommGroup V] [Module k V]
  [Group Γ] [TopologicalSpace Γ] [Group Ω] [TopologicalSpace Ω]
  {A : Sites Γ T} [∀ v, TopologicalSpace (A.D v)]
  [Fintype T]

theorem trace_discrepancy {ξ : Γ →* k} {ρ : Representation k Γ V}
    (J : Diagram A ρ (𝓝) (fun _ => 𝓝))
    (H : Conditions ξ (𝓝)) (K : ∀ v, Conditions (ξ.comp (A.loc v)) (𝓝))
    (I : ∀ v, (K v).H2 →ₗ[k] k)
    (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (J.loc v) a) = 0)
    {y : A.Top k} (hy : y ∈ Z A ξ (𝓝) (fun _ => 𝓝))
    {a : Γ → Γ → k} (la : LC₂ (𝓝) a) (e : d₂ ξ a = y.1) :
    ∃ d : ∀ v, ScalarRealization.cycles (ξ.comp (A.loc v)) (𝓝),
      (∀ v, (d v).val = A.restrict₂ a v - y.2 v) ∧
      (Data.ofLocal A H K J.loc I recip).base y = -(∑ v, I v ((K v).cls (d v))) := by
  let c := RawFibre.cob A ξ a 0
  have hc : c ∈ B A ξ (𝓝) (fun _ => 𝓝) :=
    ⟨a,0,la,fun v => (c1 k k (𝓝 : A.D v → Filter (A.D v))).zero_mem,rfl⟩
  let r := c - y
  have hr : r ∈ Z A ξ (𝓝) (fun _ => 𝓝) := Submodule.sub_mem _ (boundaries_closed ξ
    J.mul J.local_mul H.lc J.loc hc) hy
  have h₀ : r.1 = 0 := sub_eq_zero.mpr e
  have closed (v : T) : r.2 v ∈ ScalarRealization.cycles (ξ.comp (A.loc v)) (𝓝) := by
    refine mem_cycles.mpr ⟨hr.2.1 v,?_⟩
    funext g h i
    rw [hr.2.2.2 v g h i,h₀]
    rfl
  let d (v : T) : ScalarRealization.cycles (ξ.comp (A.loc v)) (𝓝) := ⟨_,closed v⟩
  refine ⟨d,fun v => ?_,?_⟩
  · funext g h
    change r.2 v g h = _
    simp [r,c,RawFibre.cob,s1]
  let D := Data.ofLocal A H K J.loc I recip
  have he : r = (0,fun v => (d v).val) := Prod.ext h₀ rfl
  have h : (∑ v, I v ((K v).cls (d v))) = D.base (c-y) := by
    rw [show c-y = (0,fun v => (d v).val) from he,Data.base_local]
    exact Finset.sum_congr rfl fun v _ => (Data.ofLocal_inv A H K J.loc I recip v (d v)).symm
  rw [h,map_sub,zero_on_B D.base_descends hc,zero_sub,neg_neg]

variable [Fintype S] {π : Γ →* Ω} {μ : Representation k Ω V}
  (R : Support A π S) (G : Diagram R.sites μ (𝓝) (fun _ => 𝓝))
  (J : Diagram A (μ.comp π) (𝓝) (fun _ => 𝓝))
  [StarRing k] [TrivialStar k] {f : Translation.Form k V} {χ : Ω →* k}
  (sim : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
  [Finite k] [∀ v, IsTopologicalGroup (A.D v)]
  [∀ v, CompactSpace (A.D v)] [∀ v, TotallyDisconnectedSpace (A.D v)]
  (deg : ∀ v ∉ Set.range R.old, Degree (A.inertia v) (A.fr v))
  (H : Conditions (χ.comp π) (𝓝)) (L : Conditions χ (𝓝))
  (K : ∀ v, Conditions ((χ.comp π).comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[k] k)
  (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (J.loc v) a) = 0)
  {z : CompactZ2 G} {w : CompactZ2 J}

theorem trace_cup (van : Vanishing χ (𝓝)) (lift : Lift R G J z w)
    (x : placeCycles μ (𝓝)) :
    traced J (Data.ofLocal A H K J.loc I recip).base_descends
      (f := f) (fun g => sim (π g)) (compactClass J w)
      ((placeBoundaries (μ.comp π) (𝓝)).mkQ (inflate π R.quotient.continuous x)) =
    traced G (Data.ofLocal R.sites L (fun i => K (R.old i)) G.loc (fun i => I (R.old i))
      (R.reciprocity deg H L K I J.loc G.loc recip)).base_descends sim
      (compactClass G z) ((placeBoundaries μ (𝓝)).mkQ x) := by
  have h := table_closed G sim z x
  obtain ⟨a,la,da⟩ := van _ h.1 h.2.2.1
  let a' (g h : Γ) := a (π g) (π h)
  have la' : LC₂ (𝓝) a' := pull_lc la R.quotient.continuous
  let y := table J f w (inflate π R.quotient.continuous x)
  have hy : y ∈ Z A (χ.comp π) (𝓝) (fun _ => 𝓝) :=
    table_closed J (fun g => sim (π g)) w _
  have e : d₂ (χ.comp π) a' = y.1 := by
    funext g h i
    have e' : d₂ χ a (π g) (π h) (π i) =
      f.pair (gl G z.val (π g) (π h)) (μ (π g * π h) (x.val (π i))) :=
      congrFun (congrFun (congrFun da (π g)) (π h)) (π i)
    change d₂ (χ.comp π) a' g h i =
      f.pair (gl J w.val g h) (μ (π (g*h)) (x.val (π i)))
    rw [lift.global_eq,map_mul,← e']
    simp only [d₂,MonoidHom.comp_apply,a',map_mul]
  obtain ⟨d,hd,ht⟩ := trace_discrepancy J H K I recip hy la' e
  obtain ⟨d₀,hd₀,ht₀⟩ := trace_discrepancy G L (fun i => K (R.old i))
    (fun i => I (R.old i)) (R.reciprocity deg H L K I J.loc G.loc recip) h la da
  refine ht.trans (Eq.trans (congrArg Neg.neg ?_) ht₀.symm)
  have old (i : S) : d (R.old i) = d₀ i := by
    apply Subtype.ext
    rw [hd,hd₀]
    funext g h
    change A.restrict₂ a' (R.old i) g h -
      f.pair (loc J w.val (R.old i) g)
        (μ (π (A.loc (R.old i) g)) (x.val (π (A.loc (R.old i) h)))) = _
    rw [lift.old_eq]
    rfl
  have off (v : T) (hv : v ∉ Set.range R.old) : I v ((K v).cls (d v)) = 0 := by
    have fac : Factors₂ (deg v hv).d (d v).val := by
      rw [hd]
      exact discrepancy_factors R G J lift x a v hv (deg v hv)
    rw [scalar_cls_zero (K v) (deg v hv) (d v) fac,map_zero]
  rw [← R.sum_old (fun v => I v ((K v).cls (d v))) off]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun t => I (R.old i) ((K (R.old i)).cls t)) (old i)

end ECPoints.Global.Support

#print axioms ECPoints.Global.Support.trace_cup
