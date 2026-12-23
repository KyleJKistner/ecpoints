import MRField.FixedSupply

/-!
# An exceptional-support estimate uniform in conductor

The two constants do not depend on the number of positions to be
reserved, nor on the eventual small-prime fraction.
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

variable {p i : ℕ} [hp : Fact p.Prime] {T : ℝ}

theorem two (v : FinPlace K) : 2 ≤ q v := by
  rw [q]
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem uniform (f : K →+* L) {ζ : L} (hz : IsPrimitiveRoot ζ (p^(i+1)))
    (hs : Ray.Regular (p^(i+1)) S) (ht : 1 ≤ T) :
    ∃ H a b : ℝ, 2 ≤ H ∧ 0 < a ∧ 0 < b ∧
      ∀ J : ℕ, 0 < J → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ D : Finset (FinPlace K), Disjoint D S → Full S D X → (∀ v ∈ D, q v ≤ T*X) →
      Euler.size ((Euler.words q (Ray.Letter (p^(i+1))) D (T*X)).filter (fun x =>
        ¬ Euler.Typical q (preferred (p^(i+1)) f) D H a b J (Euler.depth H X) x)) ≤
        ε * Euler.mass q (w (p^(i+1))) D X := by
  let N := p^(i+1)
  have hn : N ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hr : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have ha : 0 < constant K N := by
    have := degree_pos K
    unfold constant
    positivity
  let P := preferred N f
  obtain ⟨c,z,hc,supply⟩ := sampled f S (Euler.marked P)
    (fun _ => Nat.cast_nonneg _) (fun v hv h => counted f hz h (hs.tame v hv))
  obtain ⟨H,a,b,hh,ha',hb,h⟩ := Euler.profile q (w N) P ht ha hr.le hc two z
  refine ⟨H,a,b,hh,ha',hb,?_⟩
  intro J hj ε he
  filter_upwards [h J hj ε he] with X hX D hd full hD
  have up (v) (hv : v ∈ D) := w_le hn v (hs.tame v (disjoint_left.mp hd hv))
  exact hX D ⟨upper hr _ D (fun v _ => w_nonneg N v) up,
    fun v _ => Ray.letters v,up,hD,fun y hy hy' => supply y hy D (full.mono hy')⟩

end Primes
end MRField
#print axioms MRField.Primes.uniform
