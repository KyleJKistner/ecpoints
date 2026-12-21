import Bridge.PointCount
import Bridge.Displacement

/-!
# Detecting rank by a single divisibility test

If one nonzero multiple of every point is divisible modulo the old points
by a larger integer, no free quotient survives. The old subgroup need
not be saturated.
-/

noncomputable section
set_option autoImplicit false

namespace ECPoints.FG
open Module

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ N]

theorem zero_rank_of_division {s n : ℕ} (hs : 0 < s) (hlt : s < n)
    (h : ∀ x : N, ∃ y : N, s • x = n • y) : finrank ℤ N = 0 := by
  obtain ⟨e⟩ := split N
  by_contra hn
  let i : Fin (finrank ℤ N) := ⟨0, Nat.pos_of_ne_zero hn⟩
  obtain ⟨y,hy⟩ := h (e.symm (0, fun _ => 1))
  have hc := congrArg e hy
  rw [map_nsmul,map_nsmul,e.apply_symm_apply] at hc
  have hd := congrFun (congrArg Prod.snd hc) i
  change s • (1 : ℤ) = n • (e y).2 i at hd
  rw [nsmul_eq_mul,mul_one,nsmul_eq_mul] at hd
  have hdv : (n : ℤ) ∣ (s : ℤ) := ⟨_, hd⟩
  exact hlt.not_ge (Nat.le_of_dvd hs (by exact_mod_cast hdv))

theorem rank_of_quotient_zero (f : M →+ N) (hf : Function.Injective f)
    (hz : finrank ℤ (N ⧸ f.toIntLinearMap.range) = 0) :
    Module.rank ℤ N = Module.rank ℤ M := by
  let S := f.toIntLinearMap.range
  change finrank ℤ (N ⧸ S) = 0 at hz
  have he := S.finrank_quotient_add_finrank
  have ht : Module.Finite ℤ M := Module.Finite.of_injective f.toIntLinearMap hf
  rw [hz,zero_add,LinearMap.finrank_range_of_inj (f := f.toIntLinearMap) hf] at he
  rw [← Module.finrank_eq_rank,← Module.finrank_eq_rank,he]

theorem rank_of_multiples (f : M →+ N) (hf : Function.Injective f)
    (h : ∀ x : N, ∃ k : ℕ, 0 < k ∧ k • x ∈ f.range) :
    Module.rank ℤ N = Module.rank ℤ M := by
  let S := f.toIntLinearMap.range
  apply rank_of_quotient_zero f hf
  apply Module.finrank_eq_zero_iff_isTorsion.mpr
  intro z
  obtain ⟨x,rfl⟩ := S.mkQ_surjective z
  obtain ⟨k,hk,hx⟩ := h x
  refine ⟨⟨(k : ℤ),mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hk.ne')⟩,?_⟩
  change (k : ℤ) • S.mkQ x = 0
  rw [natCast_zsmul,← map_nsmul]
  exact (Submodule.Quotient.mk_eq_zero S).mpr hx

theorem rank_of_division (f : M →+ N) (hf : Function.Injective f)
    {s n : ℕ} (hs : 0 < s) (hlt : s < n)
    (h : ∀ x : N, ∃ y : N, s • x - n • y ∈ f.range) :
    Module.rank ℤ N = Module.rank ℤ M := by
  let S := f.toIntLinearMap.range
  have hz : finrank ℤ (N ⧸ S) = 0 := by
    apply zero_rank_of_division hs hlt
    intro z
    obtain ⟨x,rfl⟩ := S.mkQ_surjective z
    obtain ⟨y,hxy⟩ := h x
    refine ⟨S.mkQ y,sub_eq_zero.mp ?_⟩
    rw [← map_nsmul,← map_nsmul,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero S).mpr hxy
  exact rank_of_quotient_zero f hf hz

end ECPoints.FG

#print axioms ECPoints.FG.rank_of_multiples
#print axioms ECPoints.FG.rank_of_division
