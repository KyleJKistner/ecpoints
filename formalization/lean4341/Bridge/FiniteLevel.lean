import OAI.NumberTheory.ShaAV.Pow.Points
import OAI.NumberTheory.ShaAV.Selmer.Infinite
import OAI.NumberTheory.ShaAV.Selmer.Finite
import ECPoints.LiftProfile

/-!
# Finite levels of the OpenAI Selmer group

Work with the actual filtered colimit and its all-places local conditions.
The level map covers the entire killed subgroup. Its kernel consists
precisely of the Kummer classes of rational p-primary torsion points.
No finiteness assumption on Sha occurs in this comparison.
-/
noncomputable section
set_option autoImplicit false
namespace ECPoints.Bridge
open SAV SAV.AbVar Profile
variable {k : Type} [Field k] [CharZero k] (A : AbVar k)
  (K : Type) [Field K] [Algebra k K] [NumberField K]
  (p : ℕ) [Fact p.Prime]

theorem vanish (i : ℕ) (P : A.Point K) (a : ℕ) (hP : p^a • P = 0) :
    A.ofLevel K p i (A.pointSel K (level_pos p i) P) = 0 := by
  rw [← A.ofLevel_transition K p (Nat.le_add_left i a), A.transition_pointSel,
      Nat.add_sub_cancel, hP, map_zero, map_zero]

theorem level_kernel (i : ℕ) (x : A.Sel K (p^i)) :
    A.ofLevel K p i x = 0 ↔
      ∃ (P : A.Point K) (a : ℕ), p^a • P = 0 ∧ A.pointSel K (level_pos p i) P = x := by
  constructor
  · intro hx
    have hs : A.toSha K (p^i) x = 0 := by
      rw [← A.infToSha_ofLevel K p i, hx, map_zero]
    obtain ⟨P,rfl⟩ := (A.toSha_eq_zero K (level_pos p i) x).mp hs
    obtain ⟨j,hij,hj⟩ := A.ofLevel_zero K p i _ hx
    rw [A.transition_pointSel, A.pointSel_eq_zero] at hj
    obtain ⟨Q,hQ⟩ := hj
    refine ⟨P - p^i • Q, j-i, ?_, ?_⟩
    · rw [smul_sub,← mul_smul,← pow_add,Nat.sub_add_cancel hij,hQ,sub_self]
    · have hz := (A.pointSel_eq_zero K (level_pos p i) (p^i • Q)).mpr ⟨Q,rfl⟩
      rw [map_sub,hz,sub_zero]
  · rintro ⟨P,a,h,rfl⟩
    exact vanish A K p i P a h

/-- First correct a class whose image in Sha vanishes. -/
theorem correct_point (i : ℕ) (x : A.SelInf K p)
    (ht : p^i • x = 0) (hs : A.infToSha K p x = 0) :
    ∃ P : A.Point K, A.ofLevel K p i (A.pointSel K (level_pos p i) P) = x := by
  obtain ⟨l,z,rfl⟩ := A.exists_ofLevel K p x
  rw [← map_nsmul] at ht
  obtain ⟨j,hlj,hj⟩ := A.ofLevel_zero K p l _ ht
  rw [map_nsmul] at hj
  let y := A.transition K p l j hlj z
  have he : A.ofLevel K p j y = A.ofLevel K p l z := A.ofLevel_transition K p hlj _
  rw [← he,A.infToSha_ofLevel] at hs
  obtain ⟨P,hP⟩ := (A.toSha_eq_zero K (level_pos p j) y).mp hs
  rw [← he,← hP]
  rcases le_total j i with hji | hij
  · refine ⟨p^(i-j) • P, ?_⟩
    rw [← A.transition_pointSel K p hji,A.ofLevel_transition]
  · change p^i • y = 0 at hj
    rw [← hP,← map_nsmul, A.pointSel_eq_zero] at hj
    obtain ⟨Q,hQ⟩ := hj
    have kill : p^i • (P - p^(j-i) • Q) = 0 := by
      rw [smul_sub, ← mul_smul, ← pow_add, Nat.add_sub_of_le hij, hQ, sub_self]
    have h := vanish A K p j _ i kill
    rw [map_sub,map_sub,sub_eq_zero] at h
    refine ⟨Q,?_⟩
    rw [h,← A.transition_pointSel K p hij,A.ofLevel_transition]

/-- The level map is onto the killed subgroup, including at primes of rational torsion. -/
theorem level_range (i : ℕ) :
    (A.ofLevel K p i).range = T (A.SelInf K p) p i := by
  ext x
  rw [torsion]
  constructor
  · rintro ⟨z,rfl⟩
    rw [← map_nsmul,A.smul_sel,map_zero]
  · intro hx
    have hs : p^i • A.infToSha K p x = 0 := by rw [← map_nsmul,hx,map_zero]
    obtain ⟨y,hy⟩ := (A.mem_range_toSha K (level_pos p i) _).mpr hs
    obtain ⟨P,hP⟩ := correct_point A K p i (x - A.ofLevel K p i y)
      (by rw [smul_sub,hx,← map_nsmul,A.smul_sel,map_zero,sub_zero])
      (by rw [map_sub,A.infToSha_ofLevel,hy,sub_self])
    exact ⟨A.pointSel K (level_pos p i) P + y, by rw [map_add,hP,sub_add_cancel]⟩

#print axioms level_range
#print axioms level_kernel

end ECPoints.Bridge
