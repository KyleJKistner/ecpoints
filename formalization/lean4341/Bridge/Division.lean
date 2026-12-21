import Bridge.PointCount
import Bridge.Stability
import OAI.NumberTheory.ShaAV.Pow.Points

/-!
# Finitely many division points modulo the base group

Equal rank and unchanged torsion force every new point into the
d-division hull of the old group, for d any common Galois exponent.
For a finitely generated base that hull has finitely many cosets
whenever geometric d-torsion is finite.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ECPoints.Division
open SAV Stability Displacement

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d : ℕ}

theorem finite_mod [Module.Finite ℤ M] (hd : 0 < d) : Finite (FG.Q M d) := by
  apply Nat.finite_of_card_ne_zero
  rw [FG.point_count]
  let _ := FG.finite M
  exact (mul_pos Nat.card_pos (pow_pos hd _)).ne'

theorem finite_fibre (ht : {y : N | d • y = 0}.Finite) (b : N) :
    {y : N | d • y = b}.Finite := by
  by_cases h : ∃ y : N, d • y = b
  · obtain ⟨z,hz⟩ := h
    apply (ht.image (fun x => x + z)).subset
    intro y hy
    exact ⟨y-z, by change d • (y-z) = 0; rw [smul_sub,hz,show d • y = b from hy,sub_self],
      sub_add_cancel ..⟩
  · simp [show {y : N | d • y = b} = ∅ from Set.eq_empty_iff_forall_notMem.mpr
      (fun y hy => h ⟨y,hy⟩)]

theorem representatives [Module.Finite ℤ M] (f : M →+ N) (hd : 0 < d)
    (ht : {y : N | d • y = 0}.Finite) :
    ∃ T : Set N, T.Finite ∧ ∀ y : N, d • y ∈ f.range → ∃ x : M, y - f x ∈ T := by
  let _ := finite_mod (M := M) hd
  let π := QuotientAddGroup.mk' (FG.mult M d).range
  obtain ⟨s,hs⟩ := (QuotientAddGroup.mk'_surjective (FG.mult M d).range).hasRightInverse
  let U := Set.range (fun i : FG.Q M d => f (s i))
  have hU : U.Finite := Set.finite_range _
  refine ⟨(fun y : N => d • y) ⁻¹' U, hU.preimage' (fun b _ => finite_fibre ht b),?_⟩
  rintro y ⟨a,ha⟩
  have he : a - s (π a) ∈ (FG.mult M d).range :=
    QuotientAddGroup.eq_iff_sub_mem.mp (hs (π a)).symm
  obtain ⟨x,hx⟩ := he
  change d • x = a - s (π a) at hx
  refine ⟨x,π a,?_⟩
  change f (s (π a)) = d • (y - f x)
  rw [smul_sub,← ha,← map_nsmul,hx,map_sub,sub_sub_cancel]

theorem exponent {k K L : Type} [Field k] (A : AbVar k)
    [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [IsGalois K L] [Module.Finite ℤ (A.Point L)]
    (he : ∀ g : Gal(L/K), g^d = 1)
    (hr : Module.finrank ℤ (A.Point K) = Module.finrank ℤ (A.Point L))
    (hold : Old (up A K L)) (P : A.Point L) : d • P ∈ (up A K L).range := by
  obtain ⟨j,hj⟩ := quotient_embedding A K L hr hold
  let π := QuotientAddGroup.mk' (up A K L).range
  apply (QuotientAddGroup.eq_zero_iff (N := (up A K L).range) _).mp
  change π (d • P) = 0
  apply hj
  rw [map_zero,map_nsmul,map_nsmul]
  ext g
  obtain ⟨g,rfl⟩ := Additive.ofMul.surjective g
  change d • j (π P) (.ofMul g) = 0
  rw [← map_nsmul, ← ofMul_pow, he, ofMul_one, map_zero]

end ECPoints.Division

#print axioms ECPoints.Division.representatives
#print axioms ECPoints.Division.exponent
