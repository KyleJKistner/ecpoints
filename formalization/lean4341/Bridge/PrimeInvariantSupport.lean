import Bridge.PrimeCanonical
import Bridge.PrimeSupport

/-!
# The local scalar normalization is independent of the larger support

The coordinate selected on a rational local group is characterized
by compatibility with global restriction. With a second available
place every local class extends, using that place to balance its
invariant. Inflating the resulting global class proves compatibility
on the entire local H² group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 80000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

variable (e : Embeddings) {s t : Set Nat.Primes} {p : Nat.Primes}
  (hp : p ∈ s) (odd : 2 < p.val) (M : Marks s) (i : s ⊆ t)

include M odd in
theorem localization_surjective [Fintype s] (v : s) :
    Function.Surjective (localization e hp v) := by
  classical
  intro x
  obtain ⟨w,hw⟩ : ∃ w : s, w ≠ v := by
    by_cases h : M.q₀ = v
    · exact ⟨M.q₁,h ▸ M.distinct.symm⟩
    · exact ⟨M.q₀,h⟩
  let a := invariant e hp odd v x
  let b : s → ZMod p := Pi.single v a - Pi.single w a
  have z : ∑ q, b q = 0 := by
    simp [b,Finset.sum_sub_distrib]
  choose y hy using fun q : s =>
    invariant_onto hp e q (invariant e hp odd q) (invariant_injective e hp odd q) (b q)
  obtain ⟨u,hu⟩ := scalar_exact e hp odd M y (by simp only [hy,z])
  refine ⟨u,(invariant_injective e hp odd v) ?_⟩
  change invariant e hp odd v _ = a
  unfold localization
  rw [hu v,hy]
  simp [b,hw.symm]

def enlargeCycle (a : ScalarRealization.cycles (character hp) (𝓝)) :
    ScalarRealization.cycles (character (i hp)) (𝓝) :=
  ⟨fun g h => a.val (project i g) (project i h),by
    rw [← project_char i hp]
    exact (ScalarRealization.pull (project i)
      (fun _ => (projection_quotient (includePlaces i)).continuous.continuousAt)
      (character hp) a).property⟩

private theorem cls_transport {D k : Type} [Group D] [TopologicalSpace D] [Field k]
    {χ η : D →* k} (H : Conditions χ (𝓝)) (J : Conditions η (𝓝))
    (eq : χ = η) (a b : ScalarRealization.cycles χ (𝓝)) (u v : ScalarRealization.cycles η (𝓝))
    (ha : a.val = u.val) (hb : b.val = v.val) (hc : H.cls a = H.cls b) :
    J.cls u = J.cls v := by
  subst η
  rw [← Subtype.ext ha,← Subtype.ext hb]
  exact hc

private def onAbsolute (z : ScalarRealization.cycles (character hp) (𝓝)) :
    ScalarRealization.cycles (tateLine Bottom p) (𝓝) :=
  ⟨fun g h => z.val (QuotientGroup.mk' (ramKernel (supQ s)) g)
                    (QuotientGroup.mk' (ramKernel (supQ s)) h),
    (ScalarRealization.pull (QuotientGroup.mk' (ramKernel (supQ s)))
      (fun _ => QuotientGroup.continuous_mk.continuousAt) (character hp) z).property⟩

private theorem pull_absolute (z : ScalarRealization.cycles (character hp) (𝓝)) :
    Cyclic.inflate (supQ s) (Detection.away hp) ((globalConditions hp).cls z) =
      (Cyclic.absoluteConditions Bottom p).cls (onAbsolute hp z) :=
  ScalarRealization.res_cls (QuotientGroup.mk' (ramKernel (supQ s))) (globalConditions hp)
    (Cyclic.absoluteConditions Bottom p)
    (fun _ => QuotientGroup.continuous_mk.continuousAt) z

private theorem pull_local (v : s) (z : ScalarRealization.cycles (character hp) (𝓝)) :
    localization e hp v ((globalConditions hp).cls z) =
      (localConditions e hp v).cls (ScalarRealization.pull (loc e s v.val)
        (fun _ => (continuous_loc e s v.val).continuousAt) (character hp) z) :=
  ScalarRealization.res_cls (loc e s v.val) (globalConditions hp) (localConditions e hp v)
    (fun _ => (continuous_loc e s v.val).continuousAt) z

private theorem project_mk (g : GK Bottom) :
    project i (QuotientGroup.mk' (ramKernel (supQ t)) g) =
      QuotientGroup.mk' (ramKernel (supQ s)) g := rfl

private theorem enlarge_onAbsolute (z : ScalarRealization.cycles (character hp) (𝓝)) :
    onAbsolute hp z = onAbsolute (i hp) (enlargeCycle hp i z) := by
  apply Subtype.ext
  funext g h
  exact congrArg₂ z.val (project_mk i g).symm (project_mk i h).symm

private theorem enlarge_abs (z : ScalarRealization.cycles (character hp) (𝓝)) :
    Cyclic.inflate (supQ s) (Detection.away hp) ((globalConditions hp).cls z) =
      Cyclic.inflate (supQ t) (Detection.away (i hp))
        ((globalConditions (i hp)).cls (enlargeCycle hp i z)) := by
  refine (pull_absolute hp z).trans (Eq.trans ?_ (pull_absolute (i hp) (enlargeCycle hp i z)).symm)
  exact congrArg (Cyclic.absoluteConditions Bottom p).cls (enlarge_onAbsolute hp i z)

private theorem evaluate_local (v : s) (z : ScalarRealization.cycles (character hp) (𝓝)) :
    invariant e hp odd v (localization e hp v ((globalConditions hp).cls z)) =
    Cyclic.evaluate (pointAt (finPlace Bottom (e v.val))) odd
      (Cyclic.inflate (supQ s) (Detection.away hp) ((globalConditions hp).cls z)) :=
  (compatible e hp odd v _).trans (Cyclic.coordinate_inflation
    (supQ s) (Detection.away hp) odd _ (Detection.primeSites e s v))

theorem enlarge_compatible (v : s) (z : ScalarRealization.cycles (character hp) (𝓝)) :
    invariant e hp odd v (localization e hp v ((globalConditions hp).cls z)) =
    invariant e (i hp) odd (old i v)
      (localization e (i hp) (old i v) ((globalConditions (i hp)).cls (enlargeCycle hp i z))) :=
  (evaluate_local e hp odd v z).trans ((congrArg
    (Cyclic.evaluate (pointAt (finPlace Bottom (e v.val))) odd) (enlarge_abs hp i z)).trans
      (evaluate_local e (i hp) odd (old i v) (enlargeCycle hp i z)).symm)

private theorem enlarge_pair (v : s) (z : ScalarRealization.cycles (character hp) (𝓝)) :
    (ScalarRealization.pull (loc e s v.val)
      (fun _ => (continuous_loc e s v.val).continuousAt) (character hp) z).val =
    (ScalarRealization.pull (loc e t (old i v).val)
      (fun _ => (continuous_loc e t (old i v).val).continuousAt)
      (character (i hp)) (enlargeCycle hp i z)).val := by
  funext g h
  exact congrArg₂ z.val (DFunLike.congr_fun (project_loc e i v.val) g).symm
    (DFunLike.congr_fun (project_loc e i v.val) h).symm

include M in
theorem invariant_enlarge [Fintype s] (v : s)
    (x : ScalarRealization.cycles ((character hp).comp (loc e s v.val)) (𝓝))
    (y : ScalarRealization.cycles ((character (i hp)).comp (loc e t (old i v).val)) (𝓝))
    (ex : x.val = y.val) :
    invariant e hp odd v ((localConditions e hp v).cls x) =
      invariant e (i hp) odd (old i v) ((localConditions e (i hp) (old i v)).cls y) := by
  obtain ⟨a,ha⟩ := localization_surjective e hp odd M v ((localConditions e hp v).cls x)
  obtain ⟨z,hz⟩ := (globalConditions hp).cls_surjective a
  have ha₀ := (congrArg (localization e hp v) hz).trans ha
  let u := enlargeCycle hp i z
  let b := (globalConditions (i hp)).cls u
  have same : localization e (i hp) (old i v) b = (localConditions e (i hp) (old i v)).cls y := by
    have he : (character hp).comp (loc e s v.val) =
        (character (i hp)).comp (loc e t (old i v).val) := by
      refine (congrArg (character hp).comp (project_loc e i v.val).symm).trans ?_
      exact (MonoidHom.comp_assoc _ _ _).symm.trans
        (congrArg (fun χ => MonoidHom.comp χ (loc e t v.val)) (project_char i hp))
    let a₁ := ScalarRealization.pull (loc e s v.val)
      (fun _ => (continuous_loc e s v.val).continuousAt) (character hp) z
    let a₂ := ScalarRealization.pull (loc e t (old i v).val)
      (fun _ => (continuous_loc e t (old i v).val).continuousAt) (character (i hp)) u
    have ha' : (localConditions e hp v).cls a₁ = (localConditions e hp v).cls x :=
      (pull_local e hp v z).symm.trans ha₀
    have ea : a₁.val = a₂.val := enlarge_pair e hp i v z
    have aux := cls_transport (localConditions e hp v) (localConditions e (i hp) (old i v))
      he a₁ x a₂ y ea ex ha'
    exact (pull_local e (i hp) (old i v) u).trans aux
  refine (congrArg (invariant e hp odd v) ha₀.symm).trans ?_
  exact (enlarge_compatible e hp odd i v z).trans (congrArg (invariant e (i hp) odd (old i v)) same)

end ECPoints.Global.Prime
#print axioms ECPoints.Global.Prime.invariant_enlarge
