import MRField.Traceless
import MRField.Orbit

/-!
# Equivariant integral points and the first rank jump
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace Orbit
variable {k C : Type} [Field k] [NumberField k] (A : AbVar k)
  [CommGroup C] [Fintype C] {d : ℕ} [NeZero d] {χ : Character k}

def Rising (φ : GK k →* C) (H : Subgroup C) : Prop :=
  ∃ F : C → Geom A, Equivariant A φ F ∧ F ∈ integral H (Geom A) ∧ InfiniteOrder (F 1)

omit [NumberField k] in
theorem inverse (φ : GK k →* C) (H : Subgroup C) (h : Rising A φ H) :
    Rising A (φ⁻¹) H := by
  obtain ⟨F,hf,hz,hi⟩ := h
  refine ⟨fun i => F i⁻¹, ?_, reflection _ _ hz,by simpa⟩
  intro g i
  simp only [hf g i⁻¹,MonoidHom.inv_apply,mul_inv_rev,inv_inv,mul_comm]

theorem to_growth (h : orderOf χ = d) (H : Subgroup (Circle d))
    (hr : Rising A (Character.rotation h) H) : Growth A χ.cut := by
  obtain ⟨F,he,hz,hi⟩ := hr
  refine (growth A χ).mpr ⟨F 1,point A h F he,?_⟩
  intro n hn ht
  have hbase (g : GK k) : A.act g (n • F 1) = n • F 1 := by
    obtain ⟨x,hx⟩ := ht
    rw [← hx,A.act_toClosure]
  have all (i : Circle d) : n • F i = n • F 1 := by
    obtain ⟨g,rfl⟩ := Character.onto h i
    simpa only [map_nsmul,he g 1,mul_one] using hbase g
  have e := congrArg (n • ·) ((mem.mp hz) 1)
  simp only [trace,Finset.smul_sum,all,Finset.sum_const,Finset.card_univ,smul_zero] at e
  exact hi (Fintype.card H * n) (Nat.mul_pos Fintype.card_pos hn) (by rw [mul_smul]; exact e)

theorem jump (h : orderOf χ = d) (p : ℕ) (big : Growth A χ.cut)
    (small : ¬Growth A (χ ^ p).cut) :
    Rising A (Character.rotation h) (Last p (Circle d)) := by
  obtain ⟨x,hx,hb⟩ := (growth A χ).mp big
  obtain ⟨F,he,rfl⟩ := represent A h x hx
  let H := Last p (Circle d)
  have step : ∃ t : H, InfiniteOrder (F t.val - F 1) := by
    by_contra! bad
    unfold InfiniteOrder at bad
    push Not at bad
    choose n hn hz using bad
    let N := ∏ t, n t
    have pos : 0 < N := Finset.prod_pos fun t _ => hn t
    have e (t : H) : N • F t.val = N • F 1 := by
      obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ t)
      apply sub_eq_zero.mp
      rw [← smul_sub,show N = n t * a from ha,mul_comm,mul_smul,hz,smul_zero]
    apply small
    refine (growth A _).mpr ⟨N • F 1,?_,fun m hm => ?_⟩
    · apply (overField A _ _).mpr
      intro g hg
      rw [map_nsmul,he,mul_one]
      exact e ⟨Character.rotation h g,(Character.smaller_ker h p g).mpr hg⟩
    · rw [← mul_smul]
      exact hb _ (Nat.mul_pos hm pos)
  obtain ⟨t,ht⟩ := step
  refine ⟨_,?_,difference H F t,by simpa only [mul_one] using ht⟩
  intro g i
  rw [map_sub,he,he,mul_left_comm]

end Orbit
end MRField
#print axioms MRField.Orbit.jump
#print axioms MRField.Orbit.to_growth
