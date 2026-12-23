import MRField.Release.QACornerGap

/-!
# Entry from the deleted vertex

Evaluation at the missing corner at the first usable precision is
a locally constant crossed homomorphism satisfying the local tests.
At the final precision the matching finite cochains have the same two
initial digits as that evaluation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6800
namespace QACorner.Readings
open Finset MRField MRField.LiftGap MRChecks MRChecks.Power MRChecks.Cochains
open MRChecks.Interpolation MRScout.Scalar
variable {ι G U M : Type} [DecidableEq ι] [Group G] [TopologicalSpace G]
    {p t : ℕ} [Fact p.Prime] [AddCommGroup U] [Module (Coeff.O p t) U]
    [AddCommGroup M] {D : AddMonoid.End M} {ρ : DiscreteAction G M}
    {z : ι} {J : Finset ι}
    {F : Facets (Coeff.pi p t) z J G U}
    (q : Readings (Coeff.pi p t) U D) (L : ρ.stable D)
    (e : q.Compatible F ρ) (h : ∀ x : level D 1, p • x = 0)
local notation "π" => Coeff.pi p t
local notation "hi" => (1+(#J+1))
variable {Place : Type} {A : Place → Type} (τ : ∀ v, A v → G)
    (P : ∀ v, Submodule (Coeff.O p t) (A v → U))

theorem kills (n : ℕ) (u : U) (hu : u ∈ multiples π n U) : q.value n u = 0 := by
  have b := (q.congr n u 0).mpr (by rw [sub_zero]; exact hu)
  exact b.trans (map_zero _)

include L h e in
theorem initial (cont : F.continuous) : ρ.crossed (q.value (#J) ∘ Levels.total F) := by
  let := AddCommGroup.zmodModule h
  let := action (level.action 1 L)
  let := action (level.action hi L)
  let := (q.projection L e).levels.oldAction
  let W := (q.projection L e).levels.box
  constructor
  · have ev : Levels.total F = eval π (Lifted.coeff W) (insert z J) := by
      funext g
      simp only [Levels.total,eval,Finset.sum_apply,Pi.smul_apply,Lifted.coeff]
      rfl
    apply adic_lc _ (#J) (q.kills _)
    rw [ev,eval]
    exact (adic π G U).sum_mem fun I hs =>
      (adic π G U).smul_mem _ (continuous_coeff W cont I (mem_powerset.mp hs))
  intro g u
  have a := q.kills (#J) _ (Lifted.first W g u)
  change q.value (#J) (MRChecks.Action.factor π (F.a g) (insert z J) (z::J.toList) •
    F.base g (Levels.total F u) - Levels.total F (g*u) + Levels.total F g) = 0 at a
  rw [map_add,map_sub,← e,sub_add_eq_add_sub,sub_eq_zero] at a
  exact a.symm.trans (add_comm _ _)

omit [TopologicalSpace G] in
theorem enter (hs : ∀ v, Admissible F (τ v) (P v)) :
    q.FiniteAt τ P (#J) (q.value (#J) ∘ Levels.total F) := by
  intro v
  obtain ⟨u,hu,w,hw,ew⟩ := Submodule.mem_sup.mp (Admissible.low _ _ (hs v))
  refine ⟨u,hu,fun g => ?_⟩
  change q.value (#J) (eval π (F.raw (τ v g)) (insert z J)) = _
  rw [← F.eval_at (τ v),← ew,Pi.add_apply,map_add]
  obtain ⟨a,ea⟩ := hw
  rw [q.kills _ _ (show w g ∈ multiples π (#J) U from
    ⟨a g,by rw [ea,Pi.smul_apply]⟩),add_zero]

theorem match_local {u : G → U} (locality : q.FiniteAt τ P hi (q.value hi ∘ u))
    (close : ∀ g, u g - Levels.total F g ∈ multiples π 2 U) (v : Place) :
    (q.projection L e).localLift (τ v) (P v) u := by
  obtain ⟨a,ha,ea⟩ := locality v
  refine ⟨a,ha,fun g => Subtype.ext (ea g),?_⟩
  have step (g : A v) : a g - eval π (F.atSite (τ v)) (insert z J) g ∈ multiples π 2 U := by
    rw [F.eval_at]
    have e' := (q.congr hi (a g) (u (τ v g))).mp (ea g).symm
    have b := Submodule.add_mem _ (weaken π (show 2 ≤ hi by omega) e') (close (τ v g))
    rw [sub_add_sub_cancel] at b
    exact b
  choose w ew using step
  exact ⟨w,funext fun g => ew g⟩

end QACorner.Readings
#print axioms QACorner.Readings.initial
#print axioms QACorner.Readings.enter
#print axioms QACorner.Readings.match_local
