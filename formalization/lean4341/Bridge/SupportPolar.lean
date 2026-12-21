import Bridge.SupportLocus
import Bridge.RowAdjoint

/-!
# The dual of the new local quotient

Evaluate the summed local adjoint on a tuple supported at one
place. Consequently every functional vanishing on the unramified
conditions is represented by an unramified correction tuple, zero
at old places. There is no adjustment at the old sites.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600

namespace ECPoints.Global.Support
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization ScalarRealization.Compact
open Function Module Representation ECPoints.Local.Unramified
open scoped Topology

variable {k V Γ T : Type} [Field k] [AddCommGroup V] [Module k V]
  [Group Γ] [TopologicalSpace Γ] [Fintype T]
  {A : Sites Γ T} [∀ v, TopologicalSpace (A.D v)]
  [StarRing k] [TrivialStar k] {f : Translation.Form k V}
  {ξ : Γ →* k} {ν : Representation k Γ V}
  (J : Diagram A ν (𝓝) (fun _ => 𝓝))
  (s : ∀ g x y, f.pair (ν g x) (ν g y) = ξ g * f.pair x y)
  (H : Conditions ξ (𝓝)) (K : ∀ v, Conditions (ξ.comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[k] k)
  (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (J.loc v) a) = 0)

abbrev transfer :=
  localAdjoint J.action (Data.ofLocal A H K J.loc I recip).base_descends s

abbrev atPair (v : T) :=
  post (X := LocalAt A ν v) (Y := LocalAt A ν v) (I v) (localCup (J.action v) (K v) (f := f) (fun g => s (A.loc v g)))

theorem as_sum (x y : LocalH1 A ν (fun _ => 𝓝)) :
    transfer J s H K I recip x y =
      ∑ v, atPair J s K I v (toPlace A ν (fun _ => 𝓝) v x)
        (toPlace A ν (fun _ => 𝓝) v y) := by
  obtain ⟨a,rfl⟩ := (localBoundaries A ν (fun _ => 𝓝)).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (localBoundaries A ν (fun _ => 𝓝)).mkQ_surjective y
  let u := Data.ofLocal A H K J.loc I recip
  change u.base (0,fun v => cup11 f (ν.comp (A.loc v)) (a.val v) (b.val v)) = _
  rw [Data.base_local]
  refine Finset.sum_congr rfl fun v _ => ?_
  let av : placeCycles (ν.comp (A.loc v)) (𝓝) :=
    ⟨a.val v,a.property.1 v,congrFun a.property.2 v⟩
  let bv : placeCycles (ν.comp (A.loc v)) (𝓝) :=
    ⟨b.val v,b.property.1 v,congrFun b.property.2 v⟩
  exact Data.ofLocal_inv A H K J.loc I recip v
    (localCycle (J.action v) (f := f) (fun g => s (A.loc v g)) av bv)

theorem at_single [DecidableEq T] (x : LocalH1 A ν (fun _ => 𝓝)) (v : T)
    (y : LocalAt A ν v) :
    transfer J s H K I recip x
      ((localEquiv A ν (fun _ => 𝓝)).symm (Pi.single v y)) =
      atPair J s K I v (toPlace A ν (fun _ => 𝓝) v x) y := by
  have he (w : T) : toPlace A ν (fun _ => 𝓝) w
      ((localEquiv A ν (fun _ => 𝓝)).symm (Pi.single v y)) =
      (Pi.single v y : ∀ v, LocalAt A ν v) w :=
    congrFun ((localEquiv A ν (fun _ => 𝓝)).apply_symm_apply (Pi.single v y)) w
  rw [as_sum,Finset.sum_eq_single v,he,Pi.single_eq_same]
  · intro w _ ne
    rw [he,Pi.single_eq_of_ne ne,map_zero]
  · simp



section Inflated
variable {Ω S : Type} [Group Ω] [TopologicalSpace Ω] {π : Γ →* Ω}
  {μ : Representation k Ω V} (R : Support A π S)
  (L : Diagram A (μ.comp π) (𝓝) (fun _ => 𝓝))
  (σ : ∀ g x y, f.pair (μ (π g) x) (μ (π g) y) = ξ g * f.pair x y)
  (rec : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (L.loc v) a) = 0)
  (hinj : ∀ v, Injective (atPair L σ K I v))
  (self : ∀ v ∉ Set.range R.old, ∀ x : LocalAt A (μ.comp π) v,
    x ∈ unram A (μ.comp π) v ↔ ∀ y ∈ unram A (μ.comp π) v, atPair L σ K I v x y = 0)

include hinj self in
theorem polar (x : LocalH1 A (μ.comp π) (fun _ => 𝓝))
    (h : ∀ y ∈ locus R μ, transfer L σ H K I rec x y = 0) :
    ∃ u : localCycles A (μ.comp π) (fun _ => 𝓝), Allowed R u ∧
      localClass A (μ.comp π) (fun _ => 𝓝) u = x := by
  classical
  let ν := μ.comp π
  have test (v : T) (a : LocalAt A ν v) (ha : v ∉ Set.range R.old → a ∈ unram A ν v) :
      atPair L σ K I v (toPlace A ν (fun _ => 𝓝) v x) a = 0 := by
    rw [← at_single L σ H K I rec]
    apply h
    intro w hw
    have he : toPlace A ν (fun _ => 𝓝) w
        ((localEquiv A ν (fun _ => 𝓝)).symm (Pi.single v a)) =
        (Pi.single v a : ∀ v, LocalAt A ν v) w :=
      congrFun ((localEquiv A ν (fun _ => 𝓝)).apply_symm_apply (Pi.single v a)) w
    change toPlace A ν (fun _ => 𝓝) w _ ∈ unram A ν w
    rw [he]
    by_cases e : w = v
    · subst w
      rw [Pi.single_eq_same]
      exact ha hw
    rw [Pi.single_eq_of_ne e]
    exact Submodule.zero_mem _
  refine representative R x (fun v hv => (self v hv _).mpr
    fun a ha => test v a (fun _ => ha)) ?_
  intro v hv
  apply hinj v
  rw [map_zero]
  exact LinearMap.ext fun a => test v a (fun hn => (hn hv).elim)

include hinj self in
theorem correct [FiniteDimensional k (LocalH1 A (μ.comp π) (fun _ => 𝓝))]
    (hp : Injective (transfer L σ H K I rec)) (w : CompactH2 L)
    (h : ∀ x : placeCycles μ (𝓝),
      traced L (Data.ofLocal A H K L.loc I rec).base_descends σ w
        ((placeBoundaries (μ.comp π) (𝓝)).mkQ (inflate π R.quotient.continuous x)) = 0) :
    ∃ u : localCycles A (μ.comp π) (fun _ => 𝓝), Allowed R u ∧
      traced L (Data.ofLocal A H K L.loc I rec).base_descends σ w =
      traced L (Data.ofLocal A H K L.loc I rec).base_descends σ
        (connecting L (localClass A (μ.comp π) (fun _ => 𝓝) u)) := by
  let kill := (Data.ofLocal A H K L.loc I rec).base_descends
  obtain ⟨x,hx,he⟩ := factor (locus R μ) (Row.locate L)
    (transfer L σ H K I rec) hp (traced L kill σ w) (by
      intro y hy
      obtain ⟨z,rfl⟩ := (old_iff R L y).mp hy
      exact h z)
  obtain ⟨u,hu,rfl⟩ := polar H K I R L σ rec hinj self x hx
  refine ⟨u,hu,LinearMap.ext fun y => ?_⟩
  rw [Row.trace_conn]
  exact (he y).symm

end Inflated
end ECPoints.Global.Support
#print axioms ECPoints.Global.Support.correct
