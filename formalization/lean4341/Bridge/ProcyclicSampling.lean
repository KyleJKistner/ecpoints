import Bridge.CurveRecord

/-!
# Commutator translations for the residual sampling step

A silent element in the global derived group supplies an invertible
difference in both image branches. One commutator in the group over
the abelian base prescribes the full evaluation tuple while fixing
every abelian extension of that base.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {A B ι : Type*} [CommGroup A] [CommGroup B] (χ : GQ →* A)
local notation "L" => residual E p
local notation "V" => Leaf p

lemma difference_bijective (s : GQ) (hs : Silent E p s) :
    Function.Bijective (fun x : V => (L) s x - x) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  apply sub_eq_zero.mp
  apply (residual_silent_iff E p s).mp hs
  rw [map_sub]
  change (L) s x - x = (L) s y - y at h
  rw [← sub_eq_zero] at h ⊢
  convert h using 1
  abel

lemma comm_mul (s u : GQ) : Scalar.comm s u * (u*s) = s*u := by
  rw [Scalar.comm,mul_assoc _ u⁻¹,inv_mul_cancel_left,inv_mul_cancel_right]

lemma comm_linear (s u : GQ) (hu : (L) u = 1) : (L) (Scalar.comm s u) = 1 := by
  rw [Scalar.comm,mul_assoc _ s⁻¹ u⁻¹,← mul_inv_rev,map_mul,map_mul,hu,mul_one]
  have e : (L) (u*s) = (L) s := by rw [map_mul,hu,one_mul]
  rw [← e,← map_mul,mul_inv_cancel,map_one]


lemma comm_eval (s u : GQ) (hu : (L) u = 1) (x : residualH1 E p) :
    residualEval E p (Scalar.comm s u) (comm_linear E p s u hu) x =
      (L) s (residualEval E p u hu x) - residualEval E p u hu x := by
  obtain ⟨z,rfl⟩ := (boundaries (L) (𝓝)).mkQ_surjective x
  change z.val (Scalar.comm s u) = (L) s (z.val u) - z.val u
  have h := cycle_mul p (L) (𝓝) z (Scalar.comm s u) (u*s)
  rw [comm_mul,cycle_mul,cycle_mul,comm_linear E p s u hu,hu,
    Module.End.one_apply,Module.End.one_apply] at h
  rw [eq_sub_iff_add_eq]
  apply add_left_cancel (a := z.val s)
  exact (show z.val s + (z.val (Scalar.comm s u) + z.val u) =
    z.val (Scalar.comm s u) + (z.val u + z.val s) by abel).trans h.symm


variable [Fintype ι] (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
include hp hi

/-- A single silent element works for every target vector. The second
entry of each commutator fixes E[p] pointwise. -/
theorem commutator_values (c : ι → residualH1 E p) (hc : LinearIndependent (ZMod p) c) :
    ∃ s : χ.ker, Silent E p s.val ∧
      ∀ y : ι → V, ∃ u : χ.ker, (L) u.val = 1 ∧
      ∃ h : (L) (Scalar.comm s u).val = 1,
        ∀ i, residualEval E p (Scalar.comm s u).val h (c i) = y i := by
  obtain ⟨s,hs,h₀⟩ := silent_derived E p hp hi
  refine ⟨⟨s,MonoidHom.mem_ker.mpr (Scalar.fixes_abelian hs χ)⟩,h₀,?_⟩
  intro y
  choose v hv using fun i => (difference_bijective E p s h₀).2 (y i)
  obtain ⟨u,hu,hu',hx⟩ := joint_values E p hp hi χ c hc v
  refine ⟨⟨u,MonoidHom.mem_ker.mpr hu'⟩,hu,comm_linear E p s u hu,fun i => ?_⟩
  exact (comm_eval E p s u hu (c i)).trans (by rw [hx]; exact hv i)


/-- The side character may be abelian only over the field defined by χ. -/
theorem kernel_values (ψ : χ.ker →* B)
    (c : ι → residualH1 E p) (hc : LinearIndependent (ZMod p) c) (y : ι → V) :
    ∃ (u : χ.ker) (hu : (L) u.val = 1), ψ u = 1 ∧
      ∀ i, residualEval E p u.val hu (c i) = y i := by
  obtain ⟨s,_,hs⟩ := commutator_values E p χ hp hi c hc
  obtain ⟨u,_,hu,hy⟩ := hs y
  exact ⟨_,hu,Scalar.fixes_abelian (Scalar.comm_mem s u) ψ,hy⟩

variable (z : ι → Cycle E p) (hz : LinearIndependent (ZMod p) (classes E p z))

include hz in
theorem fibre_values (ψ : χ.ker →* B) (g : χ.ker) (y : ι → V) :
    ∃ h : χ.ker, (L) h.val = (L) g.val ∧ ψ h = ψ g ∧ values E p z h.val = y := by
  obtain ⟨u,hu,he,hx⟩ :=
    kernel_values E p χ hp hi ψ (classes E p z) hz (y - values E p z g.val)
  have ht : values E p z u.val = y - values E p z g.val := funext hx
  refine ⟨u*g,by rw [Subgroup.coe_mul,map_mul,hu,one_mul],by rw [map_mul,he,one_mul],?_⟩
  funext i
  rw [Subgroup.coe_mul,values_mul,hu,Module.End.one_apply,ht,Pi.sub_apply,sub_add_cancel]

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.difference_bijective
#print axioms ECPoints.Curve.Sampling.comm_eval
#print axioms ECPoints.Curve.Sampling.commutator_values
#print axioms ECPoints.Curve.Sampling.kernel_values
#print axioms ECPoints.Curve.Sampling.fibre_values
