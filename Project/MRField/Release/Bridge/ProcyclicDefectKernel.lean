import MRField.Release.Bridge.ProcyclicDefect

/-!
# Every class in the inflation kernel has a finite divisor

Normalize an absolute primitive by subtracting the inflation of a
constant cochain. Subtract local unramified primitives away from S.
There are finitely many nonzero inertial values, so the radical
comparison simultaneously reads off a finite divisor.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5200
namespace ECPoints.Global.Procyclic.Defect
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization
open Cyclic
open scoped Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  (S : Set (FinPlace K)) (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)

local notation "π" => QuotientGroup.mk' (ramKernel S)
local notation "k" => ZMod p
local notation "C" => quotientConditions S away

theorem normalized {x : (C).H2} (h : inflate S away x = 0) :
    ∃ (z : cycles (quotientTate S p away) (𝓝)) (f : GK K → k),
      (C).cls z = x ∧ LC₁ (𝓝) f ∧ f 1 = 0 ∧
      s1 (tateLine K p) f = (fun g h => z.val (π g) (π h)) := by
  obtain ⟨w,rfl⟩ := (C).cls_surjective x
  obtain ⟨b,hb,db⟩ := ((absoluteConditions K p).cls_zero
    (pull π (fun _ => QuotientGroup.continuous_mk.continuousAt)
      (quotientTate S p away) w)).mp h
  let t : GKS S → k := fun _ => b 1
  have ht : LC₁ (𝓝) t := fun _ => Filter.Eventually.of_forall fun _ => rfl
  let d : cycles (quotientTate S p away) (𝓝) := ⟨_,(C).cob_mem t ht⟩
  have e : (C).cls d = 0 := ((C).cls_zero d).mpr ⟨t,ht,rfl⟩
  refine ⟨w-d,b-t ∘ π,?_,difference_lc hb
    (fun _ => Filter.Eventually.of_forall fun _ => rfl),sub_self _,?_⟩
  · rw [map_sub,e,sub_zero]
  · change s1 ((quotientTate S p away).comp π) _ = _
    change s1 ((quotientTate S p away).comp π) b = _ at db
    rw [difference_s1,db,restrict_s1]
    rfl

theorem kernel_model {x : (C).H2} (h : inflate S away x = 0) :
    ∃ D : FinPlace K → k, {v | D v ≠ 0}.Finite ∧ Models S away x D := by
  obtain ⟨z,f,e,hf,h1,df⟩ := normalized S away h
  obtain ⟨lc,hd⟩ := mem_cycles.mp z.property
  have local_at (v : FinPlace K) (hv : v ∉ S) :
      ∃ b : localGal K (pointAt v) → k, LC₁ (𝓝) b ∧
        s1 ((tateLine K p).comp (resK K (pointAt v))) b = 0 ∧
        ∀ g : localGal K (pointAt v), g.val ∈ inertia v.resPrime.val →
          b g = f (resK K (pointAt v) g) := by
    have H := local_discrepancy S (quotientTate_lc S away) lc hd hf df
      v.resPrime.val (pointAt v) (by rwa [finPlace_pointAt])
    simp only [h1,sub_zero] at H
    exact H
  choose b hb hd he using local_at
  have fin : {v | ∃ (hv : v ∉ S) (g : localGal K (pointAt v)),
      g.val ∈ inertia v.resPrime.val ∧ b v hv g ≠ 0}.Finite := by
    refine (finite_inertial_support hf h1).subset ?_
    rintro v ⟨hv,g,hi,hne⟩
    exact ⟨_,⟨g,hi,rfl⟩,fun hzero => hne ((he v hv g hi).trans hzero)⟩
  obtain ⟨D,hD,hR⟩ := ram_divisor S away b fin (fun v hv => ⟨hb v hv,hd v hv⟩)
  obtain ⟨R⟩ := DivisorRoot.exists_of_finite p D hD
  refine ⟨fun v => (D v : k),hD.subset (fun v hv e' => hv (by
    change D v = 0 at e'
    change (D v : k) = 0
    rw [e',Int.cast_zero])),z,f,e,hf,h1,df,?_⟩
  rintro v hv _ ⟨g,hg,rfl⟩
  rw [← he v hv g hg,← hR R v hv g hg]
  exact eta_tame away R hv (show resK K (pointAt v) g ∈ inertiaGroup v from ⟨_,hg,rfl⟩)

/-- A finite divisor represents a unique class. Two such classes are
equal exactly when the difference is principal off S modulo p. -/
theorem kernel_iff (x : (C).H2) :
    inflate S away x = 0 ↔
      ∃ D : FinPlace K → k, {v | D v ≠ 0}.Finite ∧ Models S away x D :=
  ⟨kernel_model S away,fun ⟨_,_,h⟩ => h.inflate_zero⟩

end ECPoints.Global.Procyclic.Defect
#print axioms ECPoints.Global.Procyclic.Defect.kernel_iff
