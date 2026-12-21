import Bridge.RadicalVector
import Bridge.NorthMatchedPrimes

/-!
# A silent element over every Kummer label

This is an existence theorem. No assertion of uniformity among silent
elements is made. It also works at three with full residual image, even
when the linear and radical fields intersect nontrivially. Use the
trace identity on SL₂ to alter a lift by a silent element which kills
every label.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge

section Plane
variable {F : Type*} [Field F] (A B : SL(2,F))

theorem silent_trace :
    (∀ x : Fin 2 → F, A.val *ᵥ x = x → x = 0) ↔ A.val.trace ≠ 2 := by
  have hdet : (A.val - 1).det = 2 - A.val.trace := by
    have h : A.val.det = 1 := A.property
    simp only [det_fin_two,trace,Fin.sum_univ_two,diag_apply,Matrix.sub_apply,Matrix.one_apply,
      Fin.zero_ne_one,Ne.symm Fin.zero_ne_one,↓reduceIte] at h ⊢
    linear_combination h
  rw [ne_comm,← sub_ne_zero,← hdet,ne_eq,
    ← exists_mulVec_eq_zero_iff,not_exists]
  simp only [sub_mulVec,one_mulVec,sub_eq_zero,not_and]
  exact ⟨fun h x ne he => ne (h x he),fun h x he => by_contra fun ne => h x ne he⟩

theorem trace_product :
    (A*B).val.trace + (A*B⁻¹).val.trace = A.val.trace * B.val.trace := by
  change (A.val*B.val).trace + (A.val*B.val.adjugate).trace = _
  simp only [trace,Fin.sum_univ_two,diag_apply,Matrix.mul_apply,adjugate_fin_two]
  simp
  ring

theorem silent_choice (odd : (2 : F) ≠ 0) (hb : B.val.trace ≠ 2) :
    A.val.trace ≠ 2 ∨ (A*B).val.trace ≠ 2 ∨ (A*B⁻¹).val.trace ≠ 2 := by
  by_contra! h
  have e := trace_product A B
  rw [h.1,h.2.1,h.2.2] at e
  apply hb
  apply mul_left_cancel₀ odd
  rw [← e]
  ring

end Plane

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)

theorem silent_iff (g : BaseGal p n) :
    Silent E p g.val ↔ (special E p n g).val.trace ≠ 2 :=
  (residual_silent_iff E p g.val).trans (silent_trace (special E p n g))

theorem silent_power_iterate (s : North.GQ) (h : Silent E p s) (k : ℕ) :
    Silent E p (s ^ (p.val ^ k)) := by
  induction k with
  | zero => rwa [pow_zero,pow_one]
  | succ k ih => rw [pow_succ,pow_mul]; exact silent_power E p _ ih

variable (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  {A : Type*} [Group A] (χ : BaseGal p n →* A)

include odd hi in
/-- Every coset of a kernel of p-power exponent has a silent representative. -/
theorem silent_coset (k : ℕ) (hχ : ∀ g, χ g ^ (p.val ^ k) = 1) (g : BaseGal p n) :
    ∃ h : BaseGal p n, χ h = χ g ∧ Silent E p h.val := by
  obtain ⟨s,hs,silent⟩ := silent_derived E p odd hi
  have hmem : s ∈ BaseGal p n := by
    rw [BaseGal,cut_fixing _ (level_lc p n)]
    exact MonoidHom.mem_ker.mpr (Scalar.fixes_abelian hs _)
  let b := (⟨s,hmem⟩ : BaseGal p n) ^ (p.val ^ k)
  have hb : χ b = 1 := by rw [show b = _ from rfl,map_pow,hχ]
  have htr := (silent_iff E p n b).mp (silent_power_iterate E p s silent k)
  rcases silent_choice (special E p n g) _ (Frames.two_ne odd) htr with e | e | e
  · exact ⟨g,rfl,(silent_iff E p n g).mpr e⟩
  · refine ⟨g*b,by rw [map_mul,hb,mul_one],(silent_iff E p n _).mpr ?_⟩
    rwa [map_mul]
  · refine ⟨g*b⁻¹,by rw [map_mul,map_inv,hb,inv_one,mul_one],(silent_iff E p n _).mpr ?_⟩
    rwa [map_mul,map_inv]

variable (k : ℕ) (hk : k ≤ n+1) (B : Finset Nat.Primes)

include odd hi in
theorem silent_labels (z : Kummer.Labels B (p.val ^ k)) :
    ∃ h : BaseGal p n, Kummer.labels p n k hk B h = z ∧ Silent E p h.val := by
  obtain ⟨g,rfl⟩ := Kummer.labels_onto p n k hk B odd z
  apply silent_coset E p n odd hi _ k _ g
  intro u
  funext i
  apply Subtype.ext
  exact (Kummer.labels p n k hk B u i).property

end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.silent_coset
#print axioms ECPoints.PowerLocal.Replacement.silent_labels
