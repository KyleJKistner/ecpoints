import MRField.Release.Bridge.ProcyclicExtension
import MRField.Release.Selmer.ArithInvLift
import OAI.NumberTheory.Transcendence.Arith.MaxUnramified

/-!
# Descent of a continuous primitive after correction on inertia

For a normalized two-cochain inflated along a quotient, the restriction
of its primitive to the kernel is additive and equivariant. Its zero
subgroup inside the kernel is therefore normal and closed. On OAI's
maximal unramified quotient one may test on one chosen inertia subgroup
per omitted place. No finite generation or class group hypothesis is
used here. The prior arithmetic correction is a separate input.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Function Selmer Selmer.Bar Selmer.Primitive
open scoped Topology

variable {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]

section Kernel
variable {G H : Type} [Group G] [Group H] {r : G →* H}
  {L : H →* Module.End k V} {z : H → H → V} {b : G → V}

/-- A normalized cochain and a primitive of its inflation. -/
structure Inflated (r : G →* H) (L : H →* Module.End k V)
    (z : H → H → V) (b : G → V) : Prop where
  norm : z 1 1 = 0
  db : d1 (L.comp r) b = fun g h => z (r g) (r h)

namespace Inflated
variable (B : Inflated r L z b)

include B

theorem one : b 1 = 0 := by
  simpa only [d1,map_one,Module.End.one_apply,one_mul,sub_self,zero_add,B.norm] using
    congrFun (congrFun B.db 1) 1

theorem right_mul (g : G) {i : G} (hi : r i = 1) :
    b (g*i) = L (r g) (b i) + b g := by
  have h := congrFun (congrFun B.db g) i
  have e := congrFun (congrFun B.db g) 1
  simp only [d1,MonoidHom.comp_apply,mul_one,B.one,map_zero,zero_sub,neg_add_cancel,
    map_one] at e
  simp only [d1,MonoidHom.comp_apply,hi,← e] at h
  exact (sub_eq_zero.mp (by rw [add_sub_right_comm]; exact h)).symm

theorem left_mul (g : G) {i : G} (hi : r i = 1) :
    b (i*g) = b g + b i := by
  have h := congrFun (congrFun B.db i) g
  have e := congrFun (congrFun B.db 1) g
  simp only [d1,map_one,Module.End.one_apply,one_mul,B.one,sub_self,add_zero] at e
  simp only [d1,MonoidHom.comp_apply,hi,map_one,Module.End.one_apply,← e] at h
  exact (sub_eq_zero.mp (by rw [add_sub_right_comm]; exact h)).symm

theorem conjugate (g : G) {i : G} (hi : r i = 1) :
    b (g*i*g⁻¹) = L (r g) (b i) := by
  have conj : r (g*i*g⁻¹) = 1 := by
    rw [map_mul,map_mul,map_inv,hi,mul_one,mul_inv_cancel]
  have e := B.left_mul g conj
  rw [inv_mul_cancel_right,B.right_mul g hi,add_comm] at e
  exact (add_left_cancel e).symm

/-- On the full group b need not be a homomorphism. -/
def kernel : Subgroup G where
  carrier := {i | r i = 1 ∧ b i = 0}
  one_mem' := ⟨map_one r,B.one⟩
  mul_mem' := by
    rintro g h ⟨gr,gb⟩ ⟨hr,hb⟩
    exact ⟨by rw [map_mul,gr,hr,one_mul],by rw [B.left_mul h gr,gb,hb,add_zero]⟩
  inv_mem' := by
    rintro g ⟨gr,gb⟩
    have e := B.left_mul g⁻¹ gr
    rw [mul_inv_cancel,B.one,gb,add_zero] at e
    exact ⟨by rw [map_inv,gr,inv_one],e.symm⟩

instance : B.kernel.Normal where
  conj_mem := by
    rintro i ⟨hi,bi⟩ g
    exact ⟨by rw [map_mul,map_mul,map_inv,hi,mul_one,mul_inv_cancel],
      by rw [B.conjugate g hi,bi,map_zero]⟩

theorem closed_kernel [TopologicalSpace G] (hc : IsClosed (r.ker : Set G))
    (hb : LC₁ (𝓝) b) : IsClosed (B.kernel : Set G) :=
  hc.inter (((IsLocallyConstant.iff_eventually_eq _).mpr hb).isClosed_fiber 0)

end Inflated
end Kernel


section Quotient
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {r : G →* H} {L : H →* Module.End k V} {z : H → H → V} {b : G → V}

/-- Descent for an arbitrary quotient map. Continuity is checked by the
quotient topology, without assuming a continuous section. -/
theorem Inflated.descend (B : Inflated r L z b) (hr : Topology.IsQuotientMap r)
    (hb : LC₁ (𝓝) b) (hker : ∀ i, r i = 1 → b i = 0) :
    ∃ c : H → V, LC₁ (𝓝) c ∧ d1 L c = z ∧ c ∘ r = b := by
  obtain ⟨s,hs⟩ := hr.surjective.hasRightInverse
  let c := b ∘ s
  have e : c ∘ r = b := by
    funext g
    have h : r (g⁻¹ * s (r g)) = 1 := by rw [map_mul,map_inv,hs,inv_mul_cancel]
    have t := B.right_mul g h
    rw [mul_inv_cancel_left,hker _ h,map_zero,zero_add] at t
    exact t
  refine ⟨c,(IsLocallyConstant.iff_eventually_eq c).mp ?_,?_,e⟩
  · intro U
    rw [← hr.isOpen_preimage,← Set.preimage_comp,e]
    exact ((IsLocallyConstant.iff_eventually_eq _).mpr hb) U
  · funext g h
    obtain ⟨x,rfl⟩ := hr.surjective g
    obtain ⟨y,rfl⟩ := hr.surjective h
    have db := B.db
    rw [← e] at db
    simpa only [d1,Function.comp_apply,map_mul,MonoidHom.comp_apply] using
      congrFun (congrFun db x) y

end Quotient

section Arithmetic
variable {K : IntermediateField ℚ ℂ} [NumberField K] (S : Set (FinPlace K))
  {L : GKS S →* Module.End k V} {z : GKS S → GKS S → V} {b : GK K → V}

local notation "π" => QuotientGroup.mk' (ramKernel S)

/-- The primitive need only be zero on one designated inertia group
at each place outside S. The closed normal closure supplies the rest. -/
theorem descent_at_places (norm : z 1 1 = 0) (hb : LC₁ (𝓝) b)
    (db : d1 (L.comp π) b = fun g h => z (π g) (π h))
    (hi : ∀ v ∉ S, ∀ i ∈ inertiaGroup v, b i = 0) :
    ∃ c : GKS S → V, LC₁ (𝓝) c ∧ d1 L c = z ∧ c ∘ π = b := by
  have B : Inflated π L z b := ⟨norm,db⟩
  have hc : IsClosed ((π).ker : Set (GK K)) := by
    rw [QuotientGroup.ker_mk']
    infer_instance
  have sub : ramKernel S ≤ B.kernel := by
    apply ramKernel_le_normal S (B.closed_kernel hc hb)
    intro v hv i hi'
    exact ⟨(QuotientGroup.eq_one_iff _).mpr (inertiaGroup_le_ramKernel S hv hi'),
      hi v hv i hi'⟩
  exact B.descend (QuotientGroup.isQuotientMap_mk _) hb
    (fun _ e => (sub ((QuotientGroup.eq_one_iff _).mp e)).2)

/-- Variant using all local embeddings, as in the preceding Kummer step. -/
theorem descent (norm : z 1 1 = 0) (hb : LC₁ (𝓝) b)
    (db : d1 (L.comp π) b = fun g h => z (π g) (π h))
    (hi : ∀ {q : ℕ} [Fact q.Prime] (ι : qbar →+* Qpbar q),
      finPlace K ι ∉ S → ∀ i : localGal K ι, (i : GQp q) ∈ inertia q → b (resK K ι i) = 0) :
    ∃ c : GKS S → V, LC₁ (𝓝) c ∧ d1 L c = z ∧ c ∘ π = b := by
  apply descent_at_places S norm hb db
  rintro v hv _ ⟨i,hi',rfl⟩
  exact hi (pointAt v) (by rw [finPlace_pointAt]; exact hv) i hi'

variable {χ : GKS S →* k} {w : GKS S → GKS S → k} {a : GK K → k}

/-- Scalar specialization on one inertia subgroup per place. -/
theorem scalar_descent_at_places (norm : w 1 1 = 0) (hb : LC₁ (𝓝) a)
    (db : d₁ (χ.comp π) a = fun g h => w (π g) (π h))
    (hi : ∀ v ∉ S, ∀ i ∈ inertiaGroup v, a i = 0) :
    ∃ c : GKS S → k, LC₁ (𝓝) c ∧ d₁ χ c = w ∧ c ∘ π = a :=
  descent_at_places S (L := ArithInv.scalar χ) norm hb db hi

/-- Scalar specialization for the archive's continuous primitive. -/
theorem scalar_descent (norm : w 1 1 = 0) (hb : LC₁ (𝓝) a)
    (db : d₁ (χ.comp π) a = fun g h => w (π g) (π h))
    (hi : ∀ {q : ℕ} [Fact q.Prime] (ι : qbar →+* Qpbar q),
      finPlace K ι ∉ S → ∀ i : localGal K ι, (i : GQp q) ∈ inertia q → a (resK K ι i) = 0) :
    ∃ c : GKS S → k, LC₁ (𝓝) c ∧ d₁ χ c = w ∧ c ∘ π = a :=
  descent S (L := ArithInv.scalar χ) norm hb db hi

end Arithmetic
end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.Inflated.descend
#print axioms ECPoints.Global.Procyclic.descent_at_places
#print axioms ECPoints.Global.Procyclic.scalar_descent
