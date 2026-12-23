import MRField.Preferred

/-!
# Full-order inertia at degree-one primes of an auxiliary field

L can be any fixed number field over K containing a primitive n-th root.
For the lower bound it suffices to keep only places below absolute
degree-one places of L. The finite exceptional set S is arbitrary.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Primes
open Finset Real Prime.PIT
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {n : ℕ} {S D : Finset (FinPlace K)}

def aboveOne (f : K →+* L) (v : FinPlace K) : Prop :=
  ∃ u : FinPlace L, u.comap f = v ∧ u.f = 1

theorem one_norm (f : K →+* L) {u : FinPlace L} (hu : u.f = 1) :
    (u.comap f).asIdeal.absNorm = u.asIdeal.absNorm := by
  rw [FinPlace.absNorm_eq,FinPlace.resPrime_comap,downstairs f u hu,u.absNorm_eq,hu]

def preferred (n : ℕ) (f : K →+* L) (v : FinPlace K) (a : Ray.Letter n v) : Prop :=
  aboveOne f v ∧ orderOf a.val.val = n

theorem counted {p i : ℕ} [hp : Fact p.Prime] (f : K →+* L)
    {ζ : L} (hz : IsPrimitiveRoot ζ (p^(i+1))) {v : FinPlace K}
    (h : aboveOne f v) (ht : ¬ v.resPrime.val ∣ p^(i+1)) :
    1 ≤ Euler.marked (preferred (p^(i+1)) f) v := by
  have hd : p^(i+1) ∣ v.asIdeal.absNorm - 1 := by
    obtain ⟨u,rfl,hu⟩ := h
    rw [one_norm f hu]
    rw [FinPlace.resPrime_comap] at ht
    exact reduce hz u ht
  obtain ⟨x,hx⟩ := Ray.preferred hp.out ht hd
  rw [Euler.marked,Nat.one_le_cast]
  exact Finset.card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h,hx⟩⟩

theorem sampled_nat (f : K →+* L) (S : Finset (FinPlace K)) (g : FinPlace K → ℝ)
    (hn : ∀ v, 0 ≤ g v) (hg : ∀ v ∉ S, aboveOne f v → 1 ≤ g v) :
    ∀ᶠ m : ℕ in atTop, ∀ D, Full S D m →
      (m:ℝ)/2 ≤ 2 * degree L * Euler.theta q g D m := by
  have hL := degree_pos L
  filter_upwards [band_bound L,
    smaller.eventually (eventually_ge_atTop (S.sup fun v => v.resPrime.val)),
    eventually_ge_atTop 512] with m hb hs hm D hd
  let F := fun v => g v * log (q v)
  have hF (v) : 0 ≤ F v := mul_nonneg (hn v) (log_nonneg (large _).le)
  let B := Euler.below q D m
  have hsum : (∑ p ∈ band m, ∑ v ∈ B with v.resPrime = p, F v) ≤
      Euler.theta q g D m := by
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => hF v)
  apply hb.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*degree L))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  by_cases h : (ones L p).Nonempty
  · obtain ⟨u,hu⟩ := h
    obtain ⟨hu,h₁⟩ := mem_filter.mp hu
    have he := mem_pPlaces.mp hu
    let v := u.comap f
    have hv : v.resPrime = p := by
      unfold v
      rw [FinPlace.resPrime_comap]
      exact Subtype.ext he
    have hq : q v = p.val := by
      rw [q,one_norm f h₁,u.absNorm_eq,h₁,pow_one,he]
    obtain ⟨hp,hl⟩ := in_band.mp hp
    have hx : v ∉ S := fun hv' => hl.not_ge (hv ▸
      (Finset.le_sup (f := fun w : FinPlace K => w.resPrime.val) hv').trans hs)
    have hq' := hq.trans_le (Nat.cast_le.mpr hp)
    have hmem : v ∈ B.filter (fun w => w.resPrime = p) :=
      mem_filter.mpr ⟨Euler.mem_below.mpr ⟨hd v hx hq',hq'⟩,hv⟩
    have hb' : log m ≤ 2 * ∑ w ∈ B with w.resPrime = p, F w := by
      have hm' : 0 < ((m/16 : ℕ):ℝ) := by exact_mod_cast (show 0 < m/16 by omega)
      apply (log_half m hm).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_trans _ (single_le_sum (fun w _ => hF w) hmem)
      have h₀ := log_le_log hm' ((Nat.cast_le.mpr hl.le).trans_eq hq.symm)
      exact h₀.trans (le_mul_of_one_le_left (log_nonneg (large _).le) (hg _ hx ⟨u,rfl,h₁⟩))
    have : Fact p.val.Prime := ⟨p.property⟩
    have h₂ : ((ones L p).card : ℝ) ≤ degree L :=
      Nat.cast_le.mpr ((card_filter_le _ _).trans (card_pPlaces_le L p.val))
    exact (mul_le_mul hb' h₂ (Nat.cast_nonneg _)
      (mul_nonneg (by norm_num) (sum_nonneg fun w _ => hF w))).trans_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun v _ => hF v)

theorem sampled (f : K →+* L) (S : Finset (FinPlace K)) (g : FinPlace K → ℝ)
    (hn : ∀ v, 0 ≤ g v) (hg : ∀ v ∉ S, aboveOne f v → 1 ≤ g v) :
    ∃ c z : ℝ, 0 < c ∧ ∀ y ≥ z, ∀ D, Full S D y → c*y ≤ Euler.theta q g D y := by
  let d := degree L
  have hp : 0 < d := degree_pos _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (sampled_nat f S g hn hg)
  refine ⟨1 / (8*d),max 2 N,by positivity,?_⟩
  intro y hy D hD
  obtain ⟨hy',hy''⟩ := max_le_iff.mp hy
  have hfloor : (⌊y⌋₊:ℝ) ≤ y := Nat.floor_le (by linarith)
  have h := hN ⌊y⌋₊ (Nat.le_floor hy'') D (hD.mono hfloor)
  have he : Euler.theta q g D (⌊y⌋₊:ℝ) ≤ Euler.theta q g D y :=
    sum_le_sum_of_subset_of_nonneg (Euler.below_mono _ _ hfloor)
      (fun v _ _ => mul_nonneg (hn v) (log_nonneg (large _).le))
  have e := h.trans (mul_le_mul_of_nonneg_left he (show 0 ≤ 2*d by positivity))
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  change (⌊y⌋₊:ℝ)/2 ≤ 2*d*_ at e
  linarith [Nat.lt_floor_add_one y]

end Primes
end MRField
#print axioms MRField.Primes.sampled
#print axioms MRField.Primes.counted
