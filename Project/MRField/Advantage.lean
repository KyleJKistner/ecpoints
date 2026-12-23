import MRField.Counts

/-!
# Strict separation for every proper divisor of an exponent

No oddness or prime power assumption is needed for this estimate.
We compare all characters killed by the two integers. The lower order
ones are allowed any fixed multiplicative head start in conductor.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Primes
open Ray Finset
variable {K : Type} [Field K] [NumberField K] {m n : ℕ} {S D : Finset (FinPlace K)}

theorem w_nonneg (n : ℕ) (v : FinPlace K) : 0 ≤ w n v := Nat.cast_nonneg _

theorem w_le (hn : n ≠ 0) (v : FinPlace K) (ht : ¬ v.resPrime.val ∣ n) : w n v ≤ n :=
  Nat.cast_le.mpr ((Nat.sub_le ..).trans (Ray.choices_bounds v hn ht).2)

theorem w_gain (hd : m ∣ n) (hl : m < n) (v : FinPlace K) (ht : ¬ v.resPrime.val ∣ n) :
    w m v + bonus n v ≤ w n v := by
  have hn := (Nat.zero_le m).trans_lt hl |>.ne'
  have hm : m ≠ 0 := fun e => hn (Nat.eq_zero_of_zero_dvd (e ▸ hd))
  have ht' : ¬ v.resPrime.val ∣ m := fun h => ht (h.trans hd)
  have hm' := (choices_bounds v hm ht').2
  unfold bonus w weight
  split
  · rename_i h
    rw [Tame.enough v hn ht h]
    exact_mod_cast (show (choices m v.place - 1) + 1 ≤ n-1 by omega)
  · rw [add_zero,Nat.cast_le]
    exact Nat.sub_le_sub_right (choices_mono v hn hd) _

theorem compare_mass (hd : m ∣ n) (hl : m < n) (hs : Regular n S)
    {U T : ℝ} (hu : 0 < U) (ht : 1 ≤ T) :
    ∀ᶠ X : ℝ in atTop, ∀ D : Finset (FinPlace K), Disjoint D S →
      Full S D X → (∀ v ∈ D, q v ≤ T * X) →
      U * Euler.mass q (w m) D (T*X) ≤ Euler.mass q (w n) D X := by
  have hn := (Nat.zero_le m).trans_lt hl |>.ne'
  have hnr : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnm : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  obtain ⟨c,x,hc,prime⟩ := supply hn S
  have hA : 0 < constant K n := by have h := degree_pos K; unfold constant; positivity
  have H := Euler.compare (q (K := K)) (w m) (w n) (bonus n) hA hc hnr.le ht hu x
  filter_upwards [H] with X HX D hout full hD
  have tame (v) (hv : v ∈ D) := hs.tame v (disjoint_left.mp hout hv)
  have up (v) (hv : v ∈ D) := w_le hn v (tame v hv)
  have gain (v) (hv : v ∈ D) := w_gain hd hl v (tame v hv)
  have up' (v) (hv : v ∈ D) : w m v ≤ (n:ℝ) :=
    (le_add_of_nonneg_right (bonus_bounds n v).1).trans ((gain v hv).trans (up v hv))
  exact HX D (upper hnr _ _ (fun v _ => w_nonneg _ v) up')
    (upper hnr _ _ (fun v _ => w_nonneg _ v) up)
    (upper hnr _ _ (fun v _ => (bonus_bounds _ v).1) (fun v _ => (bonus_bounds _ v).2.trans hnm))
    hD (fun y hy hy' => prime y hy _ (full.mono hy')) up' gain

theorem advantage (K : Type) [Field K] [NumberField K] (hd : m ∣ n) (hl : m < n)
    {C : ℕ} (hc : 0 < C) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x : ℕ in atTop, r * total K m (x * C) ≤ total K n x := by
  have hn := (Nat.zero_le m).trans_lt hl |>.ne'
  have hm : m ≠ 0 := fun e => hn (Nat.eq_zero_of_zero_dvd (e ▸ hd))
  obtain ⟨S,hS,hS'⟩ := common K hm hn
  obtain ⟨B,hb,h⟩ := lower_count hS' hn
  let T : ℝ := (C:ℝ) * B
  have ht : 1 ≤ T := by
    unfold T
    rw [← Nat.cast_mul,Nat.one_le_cast]
    exact Nat.mul_pos hc hb
  let L : ℝ := (allowed S m).ncard
  have hl' : 0 < L := Nat.cast_pos.mpr (allowed_pos S hm)
  have hp : (1:ℝ) ≤ (allowed S n).ncard := by exact_mod_cast (allowed_pos S hn : 1 ≤ _)
  have htend : Tendsto (fun x : ℕ => (x:ℝ)/B) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  filter_upwards [htend.eventually (compare_mass hd hl hS' (mul_pos hr hl') ht)]
    with x hmass
  let D := domain S ((x*C : ℕ):ℝ)
  have hx : 0 ≤ ((x*C : ℕ):ℝ) := Nat.cast_nonneg _
  have hD : Disjoint D S := out ..
  have e : T * ((x:ℝ)/B) = ((x*C : ℕ):ℝ) := by
    unfold T
    rw [Nat.cast_mul]
    field_simp
  have he : Full S D ((x:ℝ)/B) :=
    (full S hx).mono (e ▸ le_mul_of_one_le_left (by positivity) ht)
  have hlow := hmass D hD he (fun v hv => e.symm ▸ (mem_domain hx).mp hv |>.1)
  rw [e] at hlow
  exact (mul_le_mul_of_nonneg_left (upper_count hS hm hD (x*C) (full S hx)) hr.le).trans
    ((le_of_eq (mul_assoc r L _).symm).trans
      (hlow.trans ((le_mul_of_one_le_left (Euler.mass_nonneg
        (D := D) (fun v _ => w_nonneg n v) q _) hp).trans (h x D hD))))

end Primes
end MRField
#print axioms MRField.Primes.advantage
