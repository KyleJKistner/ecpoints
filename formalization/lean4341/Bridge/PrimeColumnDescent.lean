import Bridge.PrimeOldDescent
import Bridge.PrimeColumnBase

/-!
# Column descent across omitted quiet primes

The affine-kernel argument of Selmer.OldContinuousDescent works
for the entire coefficient ring. Here it is applied to columns,
retaining the actual local data at each surviving prime.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision.Specialize
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

open Selmer.ContinuousFibre Selmer.Bar

variable (e : Embeddings) {s t : Set Nat.Primes} {M : Marks s} {L : Marks t}
  (i : s ⊆ t) {R W d : Type*} [CommRing R] [AddCommGroup W] [Module R W]
  {α : GKS (supQ s) →* Module.End R W}
  {β : GKS (supQ t) →* Module.End R W}
  {F : Diagram (sites e L) β (𝓝) (fun _ => 𝓝)}
  (x : OldContinuous.Columns F d) (j : d)
  (act : β = α.comp (project i))
  (silent : ∀ v : t, v.val ∉ s → (F.pos v).u1 = ⊥)

theorem at_one : x.global 1 j = 0 := by
  have h := x.global_mul 1 1 j
  rw [one_mul,map_one,Module.End.one_apply] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

def invisible : Subgroup (GKS (supQ t)) where
  carrier := {g | β g = 1 ∧ x.global g j = 0}
  one_mem' := ⟨map_one _,at_one e x j⟩
  mul_mem' := by
    rintro a b ⟨ha,ua⟩ ⟨hb,ub⟩
    exact ⟨by rw [map_mul,ha,hb,one_mul], by rw [x.global_mul,ua,ub,map_zero,zero_add]⟩
  inv_mem' := by
    rintro a ⟨ha,ua⟩
    have h : β a⁻¹ * β a = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    rw [ha,mul_one] at h
    refine ⟨h,?_⟩
    have r := x.global_mul a⁻¹ a j
    rw [inv_mul_cancel,at_one,ua,map_zero,add_zero] at r
    exact r.symm

theorem normal : (invisible e x j).Normal where
  conj_mem := by
    rintro n ⟨h,u⟩ g
    change β (g*n*g⁻¹) = 1 ∧ x.global (g*n*g⁻¹) j = 0
    constructor
    · rw [map_mul,map_mul,h,mul_one,← map_mul,mul_inv_cancel,map_one]
    · rw [x.global_mul,x.global_mul,u,map_zero,add_zero,map_mul,h,mul_one,← x.global_mul,
        mul_inv_cancel,at_one]

theorem closed_invisible : IsClosed (invisible e x j : Set (GKS (supQ t))) := by
  apply Subgroup.isClosed_of_isOpen
  apply Subgroup.isOpen_of_mem_nhds
  exact ((F.act 1).and (x.lc_global j 1)).mono fun _ h =>
    ⟨h.1.trans (map_one _),h.2.trans (at_one e x j)⟩

include act silent in
theorem on_kernel (g : GKS (supQ t)) (hg : project i g = 1) : x.global g j = 0 := by
  let := normal e x j
  have hz (v : t) (hv : v ∉ Set.range (old i)) (a : GQp v.val)
      (ha : a ∈ North.inertia v.val) : loc e t v.val a ∈ invisible e x j := by
    have he : β (loc e t v.val a) = 1 := by
      rw [act,MonoidHom.comp_apply,kill e i v hv a ha,map_one]
    have h := x.local_mem v j
    rw [silent v (outside i v hv)] at h
    have h₀ : x.localImage v a j = 0 := congrFun ((Submodule.mem_bot R).mp h) a
    have r := x.rel v a j
    change x.global (loc e t v.val a) j - x.localImage v a j =
      β (loc e t v.val a) (x.primitive v j) - x.primitive v j at r
    rw [he,Module.End.one_apply,sub_self,h₀,sub_zero] at r
    exact ⟨he,r⟩
  exact (generate e i _ (closed_invisible e x j) hz (MonoidHom.mem_ker.mpr hg)).2

include act silent in
theorem factors : ∃ y : GKS (supQ s) → W, LC₁ (𝓝) y ∧
    ∀ g, y (project i g) = x.global g j := by
  choose u hu using (projection_quotient (includePlaces i)).surjective
  let y := fun a => x.global (u a) j
  have pull (a) : y (project i a) = x.global a j := by
    let b := u (project i a)
    have eq : project i b = project i a := hu _
    have r := x.global_mul a (a⁻¹ * b) j
    have h1 : project i (a⁻¹*b) = 1 := by rw [map_mul,map_inv,eq,inv_mul_cancel]
    rw [mul_inv_cancel_left,on_kernel e i x j act silent _ h1,map_zero,add_zero] at r
    exact r
  refine ⟨y,?_,pull⟩
  intro g
  obtain ⟨a,rfl⟩ := (projection_quotient (includePlaces i)).surjective g
  apply Filter.mem_of_superset ((project_open i).image_mem_nhds (x.lc_global j a))
  rintro _ ⟨b,hb,rfl⟩
  exact (pull b).trans ((show x.global b j = x.global a j from hb).trans (pull a).symm)

end ECPoints.Global.Prime.Excision.Specialize
#print axioms ECPoints.Global.Prime.Excision.Specialize.factors
