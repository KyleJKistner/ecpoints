import Bridge.SupportLift
import Bridge.UnramifiedRank
import Bridge.CompactChase

/-!
# Global classes unramified at the added places

The old first cohomology image is exactly the new localization
preimage of the unramified conditions. The reverse implication here
is at the level of cocycles themselves. A correction class supported
at the new sites admits a tuple of cocycles literally zero at the
old sites and literally zero on the new inertias.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7400

namespace ECPoints.Global.Support
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ContinuousTail ArithDual
open Function Module Representation ECPoints.Local.Unramified
open scoped Topology

variable {k V Γ Ω S T : Type} [Field k] [AddCommGroup V] [Module k V]
  [Group Γ] [TopologicalSpace Γ] [Group Ω] [TopologicalSpace Ω]
  {A : Sites Γ T} [∀ v, TopologicalSpace (A.D v)]
  {π : Γ →* Ω} {μ : Representation k Ω V}
  (R : Support A π S) (J : Diagram A (μ.comp π) (𝓝) (fun _ => 𝓝))

abbrev LocalAt (A : Sites Γ T) [∀ v, TopologicalSpace (A.D v)] (ν : Representation k Γ V)
    (v : T) := HAt A ν (fun _ => 𝓝) v

abbrev unram (A : Sites Γ T) [∀ v, TopologicalSpace (A.D v)] (ν : Representation k Γ V)
    (v : T) : Submodule k (LocalAt A ν v) :=
  classes (ν.comp (A.loc v)) (A.inertia v)

def locus (μ : Representation k Ω V) : Submodule k (LocalH1 A (μ.comp π) (fun _ => 𝓝)) where
  carrier := {x | ∀ v ∉ Set.range R.old,
    toPlace A (μ.comp π) (fun _ => 𝓝) v x ∈ unram A (μ.comp π) v}
  zero_mem' v _ := by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' := fun h g v hv => by rw [map_add]; exact Submodule.add_mem _ (h v hv) (g v hv)
  smul_mem' := fun r _ h v hv => by rw [map_smul]; exact Submodule.smul_mem _ _ (h v hv)

/-- The inertia restriction of a local coboundary at a new site is zero. -/
theorem unram_iff (v : T) (hv : v ∉ Set.range R.old)
    (x : placeCycles ((μ.comp π).comp (A.loc v)) (𝓝)) :
    (placeBoundaries ((μ.comp π).comp (A.loc v)) (𝓝)).mkQ x ∈ unram A (μ.comp π) v ↔
      ∀ i ∈ A.inertia v, x.val i = 0 := by
  rw [unram,mem_classes]
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,he⟩ i hi
  have hb : y - x ∈ placeBoundaries ((μ.comp π).comp (A.loc v)) (𝓝) :=
    (Submodule.Quotient.eq _).mp he
  obtain ⟨t,ht⟩ := hb
  have e : y.val i - x.val i = μ (π (A.loc v i)) t - t := congrFun ht i
  rw [R.kill v hv i hi,map_one,Module.End.one_apply,sub_self,hy i hi] at e
  exact (sub_eq_zero.mp e).symm

theorem old_iff (y : PlaceH1 (μ.comp π) (𝓝)) :
    Row.locate J y ∈ locus R μ ↔ ∃ x : placeCycles μ (𝓝),
      (placeBoundaries (μ.comp π) (𝓝)).mkQ (inflate π R.quotient.continuous x) = y := by
  constructor
  · obtain ⟨a,rfl⟩ := (placeBoundaries (μ.comp π) (𝓝)).mkQ_surjective y
    intro ha
    have hf (v : T) (hv : v ∉ Set.range R.old) :
        ∀ i ∈ A.inertia v, a.val (A.loc v i) = 0 :=
      (unram_iff (μ := μ) R v hv
        ⟨a.val ∘ A.loc v,J.res1 a.property.1 v,res_closed (A := A) a v⟩).mp (ha v hv)
    obtain ⟨x,hx⟩ := one_descend R a hf
    exact ⟨x,congrArg (placeBoundaries (μ.comp π) (𝓝)).mkQ hx⟩
  · rintro ⟨x,rfl⟩ v hv
    let a := inflate π R.quotient.continuous x
    refine (unram_iff (μ := μ) R v hv
      ⟨a.val ∘ A.loc v,J.res1 a.property.1 v,res_closed (A := A) a v⟩).mpr ?_
    intro i hi
    change x.val (π (A.loc v i)) = 0
    rw [R.kill v hv i hi]
    have h := congrFun (congrFun x.property.2 1) 1
    simpa only [d1,map_one,Module.End.one_apply,one_mul,sub_self,zero_add,Pi.zero_apply] using h

theorem representative (x : LocalH1 A (μ.comp π) (fun _ => 𝓝))
    (hx : x ∈ locus R μ)
    (old : ∀ v ∈ Set.range R.old, toPlace A (μ.comp π) (fun _ => 𝓝) v x = 0) :
    ∃ u : localCycles A (μ.comp π) (fun _ => 𝓝), Allowed R u ∧
      localClass A (μ.comp π) (fun _ => 𝓝) u = x := by
  let ν := μ.comp π
  have h (v : T) : ∃ a : placeCycles (ν.comp (A.loc v)) (𝓝),
      (placeBoundaries _ (𝓝)).mkQ a = toPlace A ν (fun _ => 𝓝) v x ∧
      (v ∈ Set.range R.old → a.val = 0) ∧ (∀ i ∈ A.inertia v, a.val i = 0) := by
    by_cases hv : v ∈ Set.range R.old
    · exact ⟨0,(map_zero _).trans (old v hv).symm,fun _ => rfl,fun _ _ => rfl⟩
    obtain ⟨a,ha,ea⟩ := (mem_classes _).mp (hx v hv)
    exact ⟨a,ea,fun h => (hv h).elim,ha⟩
  choose a ha using h
  let u : localCycles A ν (fun _ => 𝓝) :=
    ⟨fun v => (a v).val,fun v => (a v).property.1,funext fun v => (a v).property.2⟩
  refine ⟨u,⟨fun s => (ha _).2.1 ⟨s,rfl⟩,fun v _ => (ha v).2.2⟩,?_⟩
  exact (localEquiv A ν (fun _ => 𝓝)).injective (funext fun v => (ha v).1)

theorem factor {U W : Type} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (L : Submodule k W) (r : U →ₗ[k] W) (p : W →ₗ[k] W →ₗ[k] k)
    (hp : Injective p) (a : U →ₗ[k] k) (h : ∀ x, r x ∈ L → a x = 0) :
    ∃ v, (∀ w ∈ L, p v w = 0) ∧ (∀ x, p v (r x) = a x) := by
  obtain ⟨ℓ,hℓ⟩ := ResidualRows.factor (L.mkQ.comp r) a
    (fun x hx => h x ((Submodule.Quotient.mk_eq_zero L).mp hx))
  obtain ⟨v,hv⟩ := Chase.perfect p hp (ℓ.comp L.mkQ)
  refine ⟨v,?_,fun x => ?_⟩
  · intro w hw
    rw [hv,LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero L).mpr hw,map_zero]
  · rw [hv]
    exact hℓ x

end ECPoints.Global.Support

#print axioms ECPoints.Global.Support.old_iff
#print axioms ECPoints.Global.Support.representative
