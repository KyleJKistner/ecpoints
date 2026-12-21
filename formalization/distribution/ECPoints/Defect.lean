import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loss of dimension along an orbit

This file addresses the rank-two projections in Part II, §3 of the nonabelian
dossier. It treats linear subspaces and rational weights. The arithmetic
identification of the weights and the transverse block calculation are separate
inputs. The result uses the width-one central loss even when the original Hall
inequality on a line fails.
-/

namespace ECPoints.Defect

open Module Submodule LinearMap

section Orbit

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

private lemma rank_on_subspace {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    (S : Submodule 𝕜 V) (g : V →ₗ[𝕜] W) :
    finrank 𝕜 (S.map g) + finrank 𝕜 (S ⊓ LinearMap.ker g : Submodule 𝕜 V) =
      finrank 𝕜 S := by
  have h := (g.comp S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype] at h
  exact h

/-- The codimension in J of the vectors whose next iterate stays in J. -/
noncomputable def loss (f : Module.End 𝕜 V) (J : Submodule 𝕜 V) : ℕ :=
  finrank 𝕜 J - finrank 𝕜 (J ⊓ J.comap f : Submodule 𝕜 V)

lemma loss_eq_rank (f : Module.End 𝕜 V) (J : Submodule 𝕜 V) :
    loss f J = finrank 𝕜 (J.map (J.mkQ.comp f)) := by
  have h := rank_on_subspace J (J.mkQ.comp f)
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at h
  unfold loss
  omega

/-- Starting with J ∩ K, we can keep the first m iterates inside J at a cost
of at most m copies of the one-step loss. -/
theorem orbit_subspace (f : Module.End 𝕜 V) (J K : Submodule 𝕜 V) (m : ℕ) :
    ∃ S : Submodule 𝕜 V, S ≤ J ⊓ K ∧ S.map (f ^ m) ≤ J ∧
      finrank 𝕜 (J ⊓ K : Submodule 𝕜 V) ≤ finrank 𝕜 S + m * loss f J := by
  induction m with
  | zero =>
    refine ⟨J ⊓ K, le_rfl, ?_, by simp⟩
    rw [pow_zero]
    exact Submodule.map_le_iff_le_comap.mpr fun _ hx => hx.1
  | succ m ih =>
    obtain ⟨S, hS, hmap, hdim⟩ := ih
    let g := (J.mkQ.comp f).comp (f ^ m)
    refine ⟨S ⊓ LinearMap.ker g, le_trans inf_le_left hS, ?_, ?_⟩
    · apply Submodule.map_le_iff_le_comap.mpr
      intro x hx
      have hzero := LinearMap.mem_ker.mp hx.2
      rw [pow_succ', Submodule.mem_comap, Module.End.mul_apply]
      exact (Submodule.Quotient.mk_eq_zero J).mp hzero
    · have hrank : finrank 𝕜 (S.map g) ≤ loss f J := by
        rw [loss_eq_rank]
        apply Submodule.finrank_mono
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨(f ^ m) x, hmap ⟨x, hx, rfl⟩, rfl⟩
      have h := rank_on_subspace S g
      rw [Nat.succ_mul]
      omega

/-- If the m-th power of f is injective on K modulo I, the excess on K
over the image of J in V/I is bounded by m times the one-step loss. -/
theorem codimension_bound (f : Module.End 𝕜 V) (J K I : Submodule 𝕜 V) (m : ℕ)
    (hinj : ∀ x ∈ K, (f ^ m) x ∈ I → x = 0) :
    finrank 𝕜 (J ⊓ K : Submodule 𝕜 V) ≤
      finrank 𝕜 (J.map I.mkQ) + m * loss f J := by
  obtain ⟨S, hS, hmap, hdim⟩ := orbit_subspace f J K m
  let g := I.mkQ.comp (f ^ m)
  have hker : S ⊓ LinearMap.ker g = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact hinj x (hS hx.1).2 ((Submodule.Quotient.mk_eq_zero I).mp (LinearMap.mem_ker.mp hx.2))
  have heq := rank_on_subspace S g
  rw [hker, finrank_bot, add_zero] at heq
  apply hdim.trans
  apply Nat.add_le_add_right
  rw [← heq]
  apply Submodule.finrank_mono
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(f ^ m) x, hmap ⟨x, hx, rfl⟩, rfl⟩

end Orbit

section Weights

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- For rational weights, the extra defect term allows a heavier line.
The constant a multiplies the excess and b multiplies the loss. -/
theorem weighted_strict (w t c : L → ℚ) (a b m : ℚ)
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hw : ∀ e, 0 < w e)
    (hc : ∀ e, 0 ≤ c e) (hstrict : ∃ e, 0 < c e)
    (hpair : ∀ i j, i ≠ j → t i + t j ≤ 0)
    (hcost : ∀ i j, i ≠ j → t i ≤ m * c j)
    (hbalance : ∀ i, m * a * w i < (m * a + b) * ∑ j ∈ Finset.univ.erase i, w j) :
    ∑ j, w j * (a * t j - b * c j) < 0 := by
  by_cases hpos : ∃ i, 0 < t i
  · obtain ⟨i, hi⟩ := hpos
    have hstep : ∀ j ∈ Finset.univ.erase i,
        m * (w j * (a * t j - b * c j)) ≤ -((m * a + b) * t i) * w j := by
      intro j hj
      have hne := (Finset.mem_erase.mp hj).1.symm
      have h1 := mul_le_mul_of_nonneg_left (hpair i j hne) (mul_pos hm ha).le
      have h2 := mul_le_mul_of_nonneg_left (hcost i j hne) hb.le
      rw [← mul_assoc, mul_comm m (w j), mul_assoc, mul_comm _ (w j)]
      apply mul_le_mul_of_nonneg_left _ (hw j).le
      linarith
    have hothers := Finset.sum_le_sum hstep
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hothers
    have hself := mul_nonneg (mul_nonneg hm.le (hw i).le) (mul_nonneg hb.le (hc i))
    have hgap := mul_lt_mul_of_pos_right (hbalance i) hi
    apply lt_of_mul_lt_mul_left _ hm.le
    rw [mul_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    linarith
  · push_neg at hpos
    obtain ⟨i, hi⟩ := hstrict
    have ht : ∀ j, a * t j ≤ 0 := fun j => mul_nonpos_of_nonneg_of_nonpos ha.le (hpos j)
    have hn : ∀ j, w j * (a * t j - b * c j) ≤ 0 := fun j =>
      mul_nonpos_of_nonneg_of_nonpos (hw j).le (sub_nonpos.mpr
        ((ht j).trans (mul_nonneg hb.le (hc j))))
    have hfirst := mul_neg_of_pos_of_neg (hw i) (sub_neg.mpr ((ht i).trans_lt (mul_pos hb hi)))
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    exact add_neg_of_neg_of_nonpos hfirst (Finset.sum_nonpos fun j _ => hn j)

end Weights

section Projection

variable {𝕜 V L : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    [Fintype L] [DecidableEq L]

/-- Signed dimension difference on the line with kernel K and image I. -/
noncomputable def excess (J K I : Submodule 𝕜 V) : ℚ :=
  (finrank 𝕜 (J ⊓ K : Submodule 𝕜 V) : ℚ) - finrank 𝕜 (J.map I.mkQ)

/-- In the plane case take K i = ker Aᵢ, I i = im Aᵢ and f i = Aᵢ²,
with each operator repeated on the required number of copies. The two
injectivity tests on distinct lines are the precise transversality assumptions. -/
theorem negative_of_transverse (J : Submodule 𝕜 V) (K I : L → Submodule 𝕜 V)
    (f : L → Module.End 𝕜 V) (w : L → ℚ) (a b : ℚ) (m : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hw : ∀ e, 0 < w e)
    (hmove : ∃ i, ∃ x ∈ J, f i x ∉ J)
    (hcross : ∀ i j, i ≠ j → ∀ x ∈ K i, x ∈ I j → x = 0)
    (hpower : ∀ i j, i ≠ j → ∀ x ∈ K i, (f j ^ m) x ∈ I i → x = 0)
    (hbalance : ∀ i, (m : ℚ) * a * w i <
        ((m : ℚ) * a + b) * ∑ j ∈ Finset.univ.erase i, w j) :
    ∑ j, w j * (a * excess J (K j) (I j) - b * loss (f j) J) < 0 := by
  apply weighted_strict w (fun i => excess J (K i) (I i))
    (fun i => (loss (f i) J : ℚ)) a b m ha hb (by positivity) hw (fun i => by positivity)
    _ _ _ hbalance
  · obtain ⟨i, x, hx, hfx⟩ := hmove
    have hlt : J ⊓ J.comap (f i) < J :=
      lt_of_le_of_ne inf_le_left fun h => hfx (h.ge hx).2
    refine ⟨i, ?_⟩
    change (0 : ℚ) < ↑(loss (f i) J)
    exact_mod_cast Nat.sub_pos_of_lt (Submodule.finrank_lt_finrank_of_lt hlt)
  · have hdim : ∀ i j, i ≠ j →
        (finrank 𝕜 (J ⊓ K i : Submodule 𝕜 V) : ℚ) ≤ finrank 𝕜 (J.map (I j).mkQ) := by
      intro i j hne
      have h := codimension_bound (f j) J (K i) (I j) 0 (by simpa using hcross i j hne)
      rw [zero_mul, add_zero] at h
      exact_mod_cast h
    intro i j hne
    dsimp only [excess]
    linarith [hdim i j hne, hdim j i hne.symm]
  · intro i j hne
    dsimp only [excess]
    rw [sub_le_iff_le_add, add_comm]
    exact_mod_cast codimension_bound (f j) J (K i) (I i) m (hpower i j hne)

end Projection

/-- Multiplying the two coefficients in the paper by p³(p²−1) gives A and B.
For m = (p−1)/2, even the larger ratio 1 + (p−1)/p⁴ gives a strict gap. -/
theorem small_imbalance (p m w s : ℚ)
    (hp : 3 ≤ p) (hm : p = 2*m + 1) (hs : 0 < s)
    (h : p^4 * (w - s) ≤ (p - 1) * s) :
    let A := p^2 * (p^2 + 1) + 2 * (p - 1)
    let B := (p - 1) * (p^2 - 1)
    m * A * w < (m * A + B) * s := by
  dsimp only
  have hpos : 0 < p := by linarith
  have h₁ : 0 < p - 1 := by linarith
  have h₂ : 0 < p^2 - 1 := by nlinarith
  have h₃ : 0 < m := by linarith
  have h₄ : 0 < p^2 * (p^2 + 1) + 2 * (p - 1) := by positivity
  have h₅ : m * (p^2 * (p^2 + 1) + 2 * (p - 1)) < p^4 * (p^2 - 1) := by
    have h₆ : m = (p - 1) / 2 := by linarith
    rw [h₆]
    have h₇ : 0 < p^4 * (p^2 - 1) - (p - 1)/2 * (p^2 * (p^2 + 1) + 2 * (p - 1)) := by
      have h₈ : 0 < p^4 - 1 := by nlinarith [sq_nonneg (p^2 - 1)]
      have h₉ : p^4 * (p^2 - 1) - (p - 1)/2 * (p^2 * (p^2 + 1) + 2 * (p - 1))
          = (p - 1)/2 * (2*p*(p^4 - 1) + p^2*(p^2 - 1) + 2) := by ring
      rw [h₉]
      exact mul_pos (div_pos h₁ (by norm_num))
        (add_pos (add_pos (mul_pos (by positivity) h₈)
          (mul_pos (by positivity) h₂)) (by norm_num))
    exact sub_pos.mp h₇
  have h₆ := mul_le_mul_of_nonneg_left h (mul_pos h₃ h₄).le
  have h₇ := mul_lt_mul_of_pos_right h₅ (mul_pos h₁ hs)
  apply lt_of_mul_lt_mul_left _ (pow_nonneg hpos.le 4)
  linarith

section Commutator

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- On ker X, commuting X across n+1 copies of Y produces the scalar (n+1)c. -/
lemma commute_power (X Y : Module.End 𝕜 V) (c : 𝕜)
    (hcomm : ∀ x, X (Y x) = Y (X x) + c • x) (x : V) (hx : X x = 0) (n : ℕ) :
    X ((Y ^ (n + 1)) x) = ((n + 1 : ℕ) : 𝕜) • (c • (Y ^ n) x) := by
  induction n with
  | zero => simp [hcomm, hx]
  | succ n ih =>
    rw [pow_succ' Y (n + 1), Module.End.mul_apply, hcomm, ih, map_smul, map_smul,
      Nat.cast_succ (n+1), add_smul, one_smul, pow_succ' Y n, Module.End.mul_apply]

/-- No factorial formula is needed. Each successive scalar is nonzero. -/
theorem transverse (X Y : Module.End 𝕜 V) (c : 𝕜) (hc : c ≠ 0)
    (hcomm : ∀ x, X (Y x) = Y (X x) + c • x) (x : V) (hx : X x = 0) (n : ℕ)
    (hchar : ∀ k : ℕ, 0 < k → k ≤ n → (k : 𝕜) ≠ 0)
    (hzero : (X ^ n) ((Y ^ n) x) = 0) : x = 0 := by
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
    rw [pow_succ X n, Module.End.mul_apply, commute_power X Y c hcomm x hx n,
      map_smul, map_smul, smul_eq_zero_iff_right (hchar (n+1) (by omega) le_rfl),
      smul_eq_zero_iff_right hc] at hzero
    exact ih (fun k hk hkn => hchar k hk (by omega)) hzero

variable {L : Type*} [Fintype L] [DecidableEq L] [FiniteDimensional 𝕜 V]

/-- For a family of nilpotent operators with nonzero scalar commutators
on distinct lines, all transversality inputs follow from the identities. -/
theorem negative_of_commutator (J : Submodule 𝕜 V) (A : L → Module.End 𝕜 V)
    (w : L → ℚ) (a b : ℚ) (m : ℕ) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hw : ∀ e, 0 < w e) (hmove : ∃ i, ∃ x ∈ J, (A i ^ 2) x ∉ J)
    (hchar : ∀ k : ℕ, 0 < k → k ≤ 2*m → (k : 𝕜) ≠ 0)
    (hnil : ∀ i, A i ^ (2*m + 1) = 0)
    (hcomm : ∀ i j, i ≠ j → ∃ c : 𝕜, c ≠ 0 ∧ ∀ x, A i (A j x) = A j (A i x) + c • x)
    (hbalance : ∀ i, (m : ℚ) * a * w i <
        ((m : ℚ) * a + b) * ∑ j ∈ Finset.univ.erase i, w j) :
    ∑ j, w j * (a * excess J (LinearMap.ker (A j)) (LinearMap.range (A j))
      - b * loss (A j ^ 2) J) < 0 := by
  apply negative_of_transverse J (fun i => LinearMap.ker (A i))
    (fun i => LinearMap.range (A i)) (fun i => A i ^ 2) w a b m ha hb hm hw hmove _ _ hbalance
  · intro i j hne x hx hx'
    obtain ⟨c, hc, h⟩ := hcomm i j hne
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx'
    apply transverse (A i) (A j) c hc h x (LinearMap.mem_ker.mp hx) (2*m) hchar
    rw [← hy, ← Module.End.mul_apply _ (A j), ← pow_succ, hnil, LinearMap.zero_apply, map_zero]
  · intro i j hne x hx hx'
    obtain ⟨c, hc, h⟩ := hcomm i j hne
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx'
    change A i y = ((A j ^ 2) ^ m) x at hy
    rw [← pow_mul] at hy
    apply transverse (A i) (A j) c hc h x (LinearMap.mem_ker.mp hx) (2*m) hchar
    rw [← hy, ← Module.End.mul_apply, ← pow_succ, hnil, LinearMap.zero_apply]

end Commutator

section Dossier

variable {𝕜 V L : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    [Fintype L] [DecidableEq L] [Nontrivial L]

/-- Specialization to the scaled coefficients in Part II, §3. The hypothesis
on each line permits a mass of up to 1 + (p−1)/p⁴ times all other lines. -/
theorem negative_of_small_imbalance (p m : ℕ) (hp : 3 ≤ p) (hm : p = 2*m+1) [CharP 𝕜 p]
    (J : Submodule 𝕜 V) (A : L → Module.End 𝕜 V) (w : L → ℚ)
    (hw : ∀ i, 0 < w i) (hmove : ∃ i, ∃ x ∈ J, (A i ^ 2) x ∉ J)
    (hnil : ∀ i, A i ^ p = 0)
    (hcomm : ∀ i j, i ≠ j → ∃ c : 𝕜, c ≠ 0 ∧ ∀ x, A i (A j x) = A j (A i x) + c • x)
    (hweight : ∀ i, (p : ℚ)^4 * (w i - ∑ j ∈ Finset.univ.erase i, w j) ≤
      ((p : ℚ) - 1) * ∑ j ∈ Finset.univ.erase i, w j) :
    let a := (p : ℚ)^2 * ((p : ℚ)^2 + 1) + 2 * ((p : ℚ) - 1)
    let b := ((p : ℚ) - 1) * ((p : ℚ)^2 - 1)
    ∑ j, w j * (a * excess J (LinearMap.ker (A j)) (LinearMap.range (A j))
      - b * loss (A j ^ 2) J) < 0 := by
  dsimp only
  have hq : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have h₁ : 0 < (p : ℚ) - 1 := by linarith
  have h₂ : 0 < (p : ℚ)^2 - 1 := by nlinarith
  refine negative_of_commutator J A w _ _ m (by positivity) (mul_pos h₁ h₂)
    (by omega) hw hmove ?_ ?_ hcomm ?_
  · intro k hk hk'
    rw [Ne, CharP.cast_eq_zero_iff 𝕜 p]
    exact Nat.not_dvd_of_pos_of_lt hk (by omega)
  · intro i
    rw [← hm, hnil]
  · intro i
    have hs : 0 < ∑ j ∈ Finset.univ.erase i, w j := by
      obtain ⟨j, hji⟩ := exists_ne i
      exact Finset.sum_pos (fun j _ => hw j) ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
    exact small_imbalance p m (w i) _ hq (by exact_mod_cast hm) hs (hweight i)

end Dossier

end ECPoints.Defect
