import MRField.Traceless

/-!
# Dividing inside the trace kernel

Take arbitrary componentwise lifts. Their trace is torsion and constant
on each coset. Subtract it once per coset to make the lifts traceless.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace Orbit
variable {C M : Type} [CommGroup C] [Fintype C] [AddCommGroup M]

theorem correct (H : Subgroup C) (F : C → M) (n : ℕ)
    (hn : ∀ i, n • trace H F i = 0) :
    ∃ G : C → M, (∀ i, n • G i = 0) ∧ ∀ i, trace H G i = trace H F i := by
  let q := QuotientGroup.mk' H
  obtain ⟨s,hs⟩ := (QuotientGroup.mk'_surjective H).hasRightInverse
  let G := fun i => if i = s (q i) then trace H F i else 0
  refine ⟨G,fun i => ?_,fun i => ?_⟩
  · unfold G
    split
    · exact hn i
    exact smul_zero _
  let t : H := ⟨s (q i) * i⁻¹,by
    apply (QuotientGroup.eq_one_iff _).mp
    change q _ = 1
    rw [map_mul,map_inv,hs,mul_inv_cancel]⟩
  have et : t.val * i = s (q i) := inv_mul_cancel_right _ _
  have e (h : H) : q (h.val * i) = q i := by
    rw [map_mul,show q h.val = 1 from (QuotientGroup.eq_one_iff _).mpr h.property,one_mul]
  rw [trace,Finset.sum_eq_single t]
  · unfold G
    rw [e,ite_eq_left et,same]
  · intro h _ ht
    have tne : h.val * i ≠ s (q i) :=
      fun u => ht (Subtype.ext (mul_right_cancel (u.trans et.symm)))
    unfold G
    rw [e,ite_eq_right tne]
  · simp

theorem divide (H : Subgroup C) (n : ℕ)
    (div : Function.Surjective (fun x : M => n • x)) :
    Function.Surjective (fun x : integral H M => n • x) := by
  intro F
  choose G hG using fun i => div (F.val i)
  change ∀ i, n • G i = F.val i at hG
  have hn (i : C) : n • trace H G i = 0 := by
    simp only [trace,Finset.smul_sum,hG]
    exact F.property i
  obtain ⟨D,hD,ht⟩ := correct H G n hn
  refine ⟨⟨G - D,?_⟩,?_⟩
  · intro i
    simp only [trace,Pi.sub_apply,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (ht i).symm
  apply Subtype.ext
  funext i
  change n • (G i - D i) = F.val i
  rw [smul_sub,hG,hD,sub_zero]

theorem divisible {k : Type} [Field k] [NumberField k] (A : AbVar k)
    (H : Subgroup C) {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun x : integral H (Geom A) => n • x) :=
  divide H n (PowAPI.surj A (AlgebraicClosure k) hn)

end Orbit
end MRField
#print axioms MRField.Orbit.divisible
