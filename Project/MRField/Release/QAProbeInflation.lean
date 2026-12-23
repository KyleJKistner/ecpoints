import MRField.Release.QAProbeLocal
import Mathlib.Topology.Algebra.Group.Quotient

/-! Continuous descent on the group unramified outside a list of sites.
A right-invariance test at all placements suffices for arbitrary cochains.
For crossed cochains the test is just vanishing on inertia. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QAProbe
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open NumberField Local Filter
open scoped Classical

namespace Inflation
variable {G V : Type} [Group G]

def periods (f : G → V) : Subgroup G where
  carrier := {t | ∀ x y, f (x * t * y) = f (x * y)}
  one_mem' := by intro x y; rw [mul_one]
  mul_mem' := by
    intro a b ha hb x y
    rw [← mul_assoc x a b,hb,ha]
  inv_mem' := by
    intro a ha x y
    have e := ha (x * a⁻¹) y
    rw [inv_mul_cancel_right] at e
    exact e.symm

instance periods_normal (f : G → V) : (periods f).Normal where
  conj_mem t ht u := by
    intro x y
    simpa only [mul_assoc,mul_inv_cancel_left] using ht (x*u) (u⁻¹*y)

theorem periods_closed [TopologicalSpace G] [IsTopologicalGroup G]
    {f : G → V} (hf : IsLocallyConstant f) : IsClosed (periods f : Set G) := by
  have e : (periods f : Set G) = ⋂ x, ⋂ y, {t | f (x*t*y) = f (x*y)} := by
    ext t
    simp only [Set.mem_iInter]
    rfl
  rw [e]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    (hf.comp_continuous ((continuous_const (y := x)).mul continuous_id |>.mul
      (continuous_const (y := y)))).isClosed_fiber _

variable {K : IntermediateField ℚ ℂ} [NumberField K] (S : FinPlace K → Prop)

def inertiaSet : Set (GK K) :=
  {t | ∃ (q : Nat.Primes) (ρ : qbar →+* Qpbar q), ¬ S (finPlace K ρ) ∧ t ∈ inertiaAt K ρ}

/-- Conjugation changes the placement without changing the finite site. -/
theorem conjugate {t : GK K} (ht : t ∈ inertiaSet S) (u : GK K) :
    u⁻¹*t*u ∈ inertiaSet S := by
  obtain ⟨q,ρ,hs,g,hg,rfl⟩ := ht
  let ρ' := ρ.comp u.val.toRingHom
  have he : finPlace K ρ = finPlace K ρ' := (finPlace_eq_iff ..).mpr (samePlace_pre ρ u)
  have hu : g.val ∈ localGal K ρ' := by
    rw [mem_localGal,show ρ' = ρ.comp u.val.toRingHom from rfl,resQ_pre]
    exact (GK K).mul_mem ((GK K).mul_mem ((GK K).inv_mem u.prop)
      ((mem_localGal K ρ).mp g.prop)) u.prop
  exact ⟨q,ρ',he ▸ hs,⟨_,hu⟩,hg,Subtype.ext (resQ_pre ρ u.val g.val)⟩

def kernel : Subgroup (GK K) := (Subgroup.normalClosure (inertiaSet S)).topologicalClosure

instance normal : (kernel S).Normal := Subgroup.is_normal_topologicalClosure _

abbrev Quotient := GK K ⧸ kernel S

def Inflated (f : GK K → V) :=
  ∃ r : Quotient S → V, IsLocallyConstant r ∧ ∀ g, f g = r (QuotientGroup.mk g)

theorem member {t : GK K} (ht : t ∈ inertiaSet S) : t ∈ kernel S :=
  (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ht))

variable {S} {f : GK K → V}

theorem Inflated.locally (hf : Inflated S f) : IsLocallyConstant f := by
  obtain ⟨r,hr,eq⟩ := hf
  rw [funext eq]
  exact hr.comp_continuous QuotientGroup.continuous_mk

theorem Inflated.right (hf : Inflated S f) {t : GK K} (ht : t ∈ inertiaSet S) (g : GK K) :
    f (g*t) = f g := by
  obtain ⟨r,_,eq⟩ := hf
  rw [eq,eq g]
  apply congrArg r
  change QuotientGroup.mk' (kernel S) (g*t) = QuotientGroup.mk' (kernel S) g
  rw [map_mul,QuotientGroup.mk'_apply _ t,(QuotientGroup.eq_one_iff _).mpr (member S ht),mul_one]

theorem Inflated.inertia (hf : Inflated S f) {q : Nat.Primes} (ρ : qbar →+* Qpbar q)
    (hout : ¬ S (finPlace K ρ)) {g : GK K} (hg : g ∈ inertiaAt K ρ) : f g = f 1 := by
  simpa only [one_mul] using hf.right (t := g) ⟨q,ρ,hout,hg⟩ 1

/-- Invariance under right multiplication at every unlisted placement
implies actual continuous descent, including the closure of the kernel. -/
theorem of_right (hf : IsLocallyConstant f)
    (h : ∀ t ∈ inertiaSet S, ∀ g, f (g*t) = f g) : Inflated S f := by
  have hp : kernel S ≤ periods f := by
    apply Subgroup.topologicalClosure_minimal _ _ (periods_closed hf)
    apply Subgroup.normalClosure_le_normal
    intro t ht x y
    simpa only [mul_assoc,mul_inv_cancel_left] using h _ (conjugate S ht y) (x*y)
  let q : GK K → Quotient S := QuotientGroup.mk
  have sur : Function.Surjective q := QuotientGroup.mk_surjective
  let r (w : Quotient S) := f (sur w).choose
  have he (g : GK K) : f g = r (q g) := by
    let x := (sur (q g)).choose
    have e : x⁻¹ * g ∈ kernel S := QuotientGroup.eq.mp (sur (q g)).choose_spec
    simpa only [mul_inv_cancel_left,mul_one] using (hp e) x 1
  refine ⟨r,?_,he⟩
  intro D
  apply (QuotientGroup.isQuotientMap_mk (kernel S)).isCoinducing.isOpen_preimage.mp
  change IsOpen ((r ∘ q) ⁻¹' D)
  rw [← show f = r ∘ q from funext he]
  exact hf D

theorem Inflated.mono {T : FinPlace K → Prop} (hf : Inflated S f)
    (h : ∀ w, S w → T w) : Inflated T f := by
  apply of_right hf.locally
  rintro t ⟨q,ρ,hρ,ht⟩
  exact hf.right ⟨q,ρ,mt (h _) hρ,ht⟩

theorem Inflated.post {Y : Type} (hf : Inflated S f) (φ : V → Y) : Inflated S (φ ∘ f) := by
  obtain ⟨r,hr,e⟩ := hf
  exact ⟨φ ∘ r,hr.comp _,fun g => congrArg φ (e g)⟩

theorem of_crossed [AddCommGroup V] [DistribMulAction (GK K) V]
    (hf : IsLocallyConstant f) (hx : MRChecks.Cochains.Crossed f)
    (hz : ∀ t ∈ inertiaSet S, f t = 0) : Inflated S f :=
  of_right hf fun t ht g => by rw [hx,hz t ht,smul_zero,add_zero]

end Inflation
end QAProbe
#print axioms QAProbe.Inflation.periods_closed
#print axioms QAProbe.Inflation.conjugate
#print axioms QAProbe.Inflation.member
#print axioms QAProbe.Inflation.Inflated.locally
#print axioms QAProbe.Inflation.Inflated.right
#print axioms QAProbe.Inflation.Inflated.inertia
#print axioms QAProbe.Inflation.of_right
#print axioms QAProbe.Inflation.Inflated.mono
#print axioms QAProbe.Inflation.Inflated.post
#print axioms QAProbe.Inflation.of_crossed
