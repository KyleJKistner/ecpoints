import Bridge.QuotientRank
import Bridge.LocalTwistTuples

/-!
# Rank transfer from the zero-sum orbit module

The integral multiple is the degree of the orbit. Subtracting the trace
from each scaled conjugate gives an invariant under the signed action.
Division of these tuples gives division modulo the old subgroup.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ECPoints.FG

open Module

theorem rank_of_division_torsion {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ N] (f : M →+ N) (hf : Function.Injective f)
    {s n : ℕ} (hs : 0 < s) (hlt : s < n)
    (h : ∀ x : N, ∃ (y : N) (m : ℕ), 0 < m ∧ m • (s • x - n • y) ∈ f.range) :
    Module.rank ℤ N = Module.rank ℤ M := by
  let S := f.toIntLinearMap.range
  apply rank_of_quotient_zero f hf
  change finrank ℤ (N ⧸ S) = 0
  obtain ⟨e⟩ := split (N ⧸ S)
  by_contra hn
  let i : Fin (finrank ℤ (N ⧸ S)) := ⟨0, Nat.pos_of_ne_zero hn⟩
  obtain ⟨x,hx⟩ := S.mkQ_surjective (e.symm (0, fun _ => 1))
  obtain ⟨y,m,hm,hy⟩ := h x
  have hq : S.mkQ (m • (s • x - n • y)) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hy
  rw [map_nsmul,map_sub,map_nsmul,map_nsmul,hx,smul_sub,sub_eq_zero] at hq
  have hc := congrArg e hq
  rw [map_nsmul,map_nsmul,map_nsmul,map_nsmul,e.apply_symm_apply] at hc
  have hd := congrFun (congrArg Prod.snd hc) i
  change m • s • (1 : ℤ) = m • n • (e (S.mkQ y)).2 i at hd
  simp only [nsmul_eq_mul,mul_one] at hd
  have hdv : (n : ℤ) ∣ (s : ℤ) :=
    ⟨_, mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0) hd⟩
  exact hlt.not_ge (Nat.le_of_dvd hs (by exact_mod_cast hdv))

end ECPoints.FG

namespace ECPoints.PadicChart.Twist
open Selmer.SwitchRing.Frame.Arithmetic
open Function

variable {G A : Type} [Group G] [AddCommGroup A] {p : ℕ} [NeZero p]
  (a : G →* AddMonoid.End A) (χ : Additive G →+ Fin p)

theorem trace_tuple (sur : Surjective χ) (x : A)
    (fixed : ∀ g : G, χ (.ofMul g) = 0 → a g x = x) :
    ∃ (z : Tuples p A) (t : A), (∀ g, action a χ g z = z) ∧ (∀ g, a g t = t) ∧
      z.val 0 = p • x - t := by
  choose σ hσ using (show ∀ i, ∃ g : G, χ (.ofMul g) = i from fun i => by
    obtain ⟨g,h⟩ := sur i
    exact ⟨g.toMul,h⟩)
  let u := fun i => a (σ i) x
  have orb (g : G) (i : Fin p) : a g (u (i - χ (.ofMul g))) = u i := by
    unfold u
    let h := (σ i)⁻¹ * (g * σ (i - χ (.ofMul g)))
    have hh : χ (.ofMul h) = 0 := by
      change χ (-Additive.ofMul (σ i) +
        (.ofMul g + .ofMul (σ (i - χ (.ofMul g))))) = 0
      rw [map_add,map_add,map_neg,hσ,hσ]
      abel
    have he := congrArg (a (σ i)) (fixed h hh)
    change (a (σ i) * a h) x = a (σ i) x at he
    rw [← map_mul,show σ i * h = g * σ (i - χ (.ofMul g)) by
      unfold h; rw [mul_inv_cancel_left],map_mul] at he
    exact he
  let t := ∑ i, u i
  have ht (g : G) : a g t = t := by
    unfold t
    rw [map_sum,← Equiv.sum_comp (Equiv.subRight (χ (.ofMul g))) (fun i => a g (u i))]
    exact Finset.sum_congr rfl (fun i _ => orb g i)
  let z : Tuples p A := ⟨fun i => p • u i - t,by
    change ∑ i, (p • u i - t) = 0
    rw [Finset.sum_sub_distrib,← Finset.smul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin]
    exact sub_self _⟩
  refine ⟨z,t,fun g => ?_,ht,?_⟩
  · apply Subtype.ext
    funext i
    change a g (p • u (i - χ (.ofMul g)) - t) = p • u i - t
    rw [map_sub,map_nsmul,orb,ht]
  · change p • a (σ 0) x - t = p • x - t
    rw [fixed _ (hσ 0)]


theorem rank_of_tuple_division {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ N] (f : M →+ N) (j : N →+ A)
    (hf : Injective f) (hj : Injective j) (sur : Surjective χ)
    (old : ∀ t : A, (∀ g, a g t = t) → t ∈ (j.comp f).range)
    (top : ∀ x : A, x ∈ j.range ↔ ∀ g : G, χ (.ofMul g) = 0 → a g x = x)
    {k n : ℕ} (hk : 0 < k) (hlt : k * p < n)
    (divide : ∀ z : Tuples p A, (∀ g, action a χ g z = z) →
      ∃ y : Tuples p A, (∀ g, action a χ g y = y) ∧ IsOfFinAddOrder (k • z - n • y)) :
    Module.rank ℤ N = Module.rank ℤ M := by
  apply FG.rank_of_division_torsion f hf (Nat.mul_pos hk (NeZero.pos p)) hlt
  intro x
  obtain ⟨z,t,hz,ht,h0⟩ := trace_tuple a χ sur (j x) ((top _).mp ⟨x,rfl⟩)
  obtain ⟨y,hy,hd⟩ := divide z hz
  have hy₀ : y.val 0 ∈ j.range := by
    apply (top _).mpr
    intro g hg
    have h := congrFun (congrArg Subtype.val (hy g)) 0
    rw [action_apply,hg,sub_zero] at h
    exact h
  obtain ⟨w,hw⟩ := hy₀
  obtain ⟨u,hu⟩ := old t ht
  obtain ⟨m,hm,hz'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hd
  refine ⟨w,m,hm,m • k • u,hj ?_⟩
  have he : m • (k • z.val 0 - n • y.val 0) = 0 := congrFun (congrArg Subtype.val hz') 0
  rw [h0,smul_sub k,sub_right_comm,smul_sub,sub_eq_zero] at he
  simp only [map_nsmul,map_sub]
  rw [← AddMonoidHom.comp_apply,hu,hw,mul_smul k p]
  exact he.symm

end ECPoints.PadicChart.Twist

#print axioms ECPoints.PadicChart.Twist.trace_tuple
#print axioms ECPoints.PadicChart.Twist.rank_of_tuple_division
