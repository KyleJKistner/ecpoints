import MRField.DegreeCost
import MRField.ProductFailure

/-!
# Removing high-degree exceptions before selecting a product
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : Type} [Field L] [NumberField L]
  {S : Finset (FinPlace (Arch.number k))} {n : ℕ} [NeZero n]
  {p m : ℕ} [hp : Fact p.Prime]

open Cells Euler
variable {A : Type} {a b X U ε : ℝ} {i J x : ℕ}
  {c : Atom (Arch.number k) n → A} {P : A → Prop}
  {f : Arch.number k →+* L}

variable {ν : Hecke (Arch.number k)} {T : Finset (Key (Arch.number k) n A)}
  {B : ℕ} {H : ℝ}

def exception (S : Finset (FinPlace (Arch.number k))) (n : ℕ) [NeZero n]
    (B : ℕ) (H : ℝ) (J x : ℕ) :=
  {z ∈ samples S n (2*x) | hits (higher (threshold H (steps H B x) J)) z.2.1}

theorem rare (hn : 1 < n) (hs : Regular n S) (hh : 2 ≤ H) (hB : 0 < B) (hj : 0 < J)
    (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ((exception S n B H J x).ncard:ℝ) ≤
      ε * (samples S n (2*x)).ncard := by
  let T := 2*(B:ℝ)
  have ht : 1 ≤ T := by
    have hb : (1:ℝ) ≤ B := Nat.one_le_cast.mpr hB
    unfold T; linarith
  have hlim : Tendsto (fun x : ℕ => (x:ℝ)/B) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  filter_upwards [hlim.eventually (high_negligible hn hs ht hh hj he)] with x hx
  let X := (x:ℝ)/B
  have h₀ : 0 ≤ X := by unfold X; positivity
  have ht' : T*X = 2*x := by unfold T X; field_simp
  obtain ⟨hd,hf,hD⟩ := scaled_domain S h₀ ht
  specialize hx _ hd hf hD
  have hm : mass q (w n) (domain S (T*X)) X ≤ mass q (w n) (domain S (T*X)) (T*X) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro s h
      obtain ⟨hd,hq⟩ := mem_window.mp h
      exact mem_window.mpr ⟨hd,hq.trans (le_mul_of_one_le_left h₀ ht)⟩
    · exact fun _ _ _ => val_nonneg fun v _ => w_nonneg n v
  rw [exception,← ht',support_event S n (T*X)
    (fun y => hits (higher (threshold H (steps H B x) J)) y.1),samples_card,mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left hm he.le)) (Nat.cast_nonneg _)

theorem remaining {A : Type} {E D R : Set A} (hE : E.Finite) (hR : R.Finite)
    (he : 0 < ε) (hr : (R.ncard:ℝ) ≤ ε/2*D.ncard)
    (h : ε < (E.ncard:ℝ)/D.ncard) : ε/2*D.ncard < ((E \ R).ncard:ℝ) := by
  have hd : 0 < (D.ncard:ℝ) := by
    by_contra! hz
    rw [le_antisymm hz (Nat.cast_nonneg _),div_zero] at h
    exact he.not_gt h
  have hu : (E.ncard:ℝ) ≤ ((E \ R).ncard:ℝ) + (R.ncard:ℝ) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr ((Set.ncard_le_ncard (show E ⊆ E \ R ∪ R from by
      intro e hx; by_cases he : e ∈ R
      · exact .inr he
      exact .inl ⟨hx,he⟩) (hE.sdiff.union hR)).trans (Set.ncard_union_le _ _))
  linarith [(lt_div_iff₀ hd).mp h]

end Sampling
end MRField
#print axioms MRField.Sampling.rare
