import MRField.Dominated
import MRField.RankCriterion

/-!
# Comparing the marked experiment and the product sample

We may drop the exceptional shapes and dominate the remaining sample
by a product count at twice the original cutoff. Each retained point
is counted once and tested for the actual conductor and order.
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

abbrev Trial (k : Type) [Field k] [NumberField k] (n : ℕ) :=
  Hecke (Arch.number k) × Packet n (Arch.number k)

def decode (s : Section S n) (z : Trial k n) : Character k :=
  (Arch.idele k).symm (s.assemble z)

theorem encoded (s : Section S n) (hs : Regular n S) (x : ℕ) {χ : Character k}
    (hχ : χ ∈ marks k n x) :
    ∃ z ∈ samples S n x, decode s z = χ := by
  obtain ⟨h,hc⟩ := marks_sub k x hχ
  have hψ : Arch.idele k χ ∈ characters (Arch.number k) n x :=
    ⟨by rw [← map_pow,h,map_one],hc⟩
  obtain ⟨z,hz,he⟩ := subset_samples s hs le_rfl hψ
  exact ⟨z,hz,by rw [decode,he,MulEquiv.symm_apply_apply]⟩

theorem widen {x : ℕ} {z : Trial k n} (h : z ∈ samples S n x) : z ∈ samples S n (2*x) := by
  have hx : (x:ℝ) ≤ 2*x := by linarith [Nat.cast_nonneg (α := ℝ) x]
  have h' := Euler.mem_words.mp (Finset.mem_coe.mp h.2)
  obtain ⟨hd,hq⟩ := Euler.mem_window.mp h'
  refine ⟨h.1,Finset.mem_coe.mpr (Euler.mem_words.mpr (Euler.mem_window.mpr ⟨?_,hq.trans hx⟩))⟩
  intro v hv
  obtain ⟨hq,hs⟩ := (mem_domain (Nat.cast_nonneg _)).mp (hd hv)
  exact (mem_domain (by positivity)).mpr ⟨hq.trans hx,hs⟩

theorem sufficient (s : Section S n) (hs : Regular n S) (x : ℕ) :
    (marks k n x).ncard ≤ (samples S n (2*x)).ncard := by
  apply le_trans _ (Set.ncard_image_le (f := decode s) (samples_finite S n (2*x)))
  apply Set.ncard_le_ncard _ ((samples_finite S n (2*x)).image _)
  intro χ hχ
  obtain ⟨z,hz,he⟩ := encoded s hs x hχ
  exact ⟨z,widen hz,he⟩

def kept (s : Section S n) (P : Character k → Prop) (x : ℕ)
    (R : Set (Trial k n)) :=
  {z ∈ samples S n x | z ∉ R ∧ decode s z ∈ marks k n x ∧ P (decode s z)}

theorem lower (s : Section S n) (P : Character k → Prop) (x : ℕ)
    (R : Set (Trial k n)) :
    (kept s P x R).ncard ≤ {χ ∈ marks k n x | P χ}.ncard := by
  have hi : Set.InjOn (decode s) (kept s P x R) :=
    fun _ hz _ hw e => no_duplicates s _ hz.1 hw.1 ((Arch.idele k).symm.injective e)
  rw [← hi.ncard_image]
  refine Set.ncard_le_ncard ?_ ((marks_finite k x (NeZero.ne n)).sep P)
  rintro _ ⟨z,hz,rfl⟩
  exact hz.2.2

theorem upper (s : Section S n) (hs : Regular n S) (P : Character k → Prop) (x : ℕ)
    {R : Set (Trial k n)} (hr : R.Finite) :
    {χ ∈ marks k n x | P χ}.ncard ≤ (kept s P x R).ncard + R.ncard := by
  have hf : (kept s P x R).Finite := (samples_finite S n x).sep _
  refine le_trans ?_ ((Set.ncard_image_le (f := decode s) (hf.union hr)).trans
    (Set.ncard_union_le _ _))
  apply Set.ncard_le_ncard _ ((hf.union hr).image _)
  rintro χ ⟨hχ,hp⟩
  obtain ⟨z,hz,rfl⟩ := encoded s hs x hχ
  by_cases h : z ∈ R
  · exact ⟨z,Or.inr h,rfl⟩
  · exact ⟨z,Or.inl ⟨hz,h,hχ,hp⟩,rfl⟩

theorem at_most_twice (k : Type) [Field k] [NumberField k] (p m : ℕ) [hp : Fact p.Prime] :
    ∀ᶠ x : ℕ in atTop, total (Arch.number k) (p^(m+1)) x ≤
      2 * (marks k (p^(m+1)) x).ncard := by
  filter_upwards [MRField.advantage k hp.out m (C := 1) one_pos (r := 1) one_pos] with x h
  rw [all_count,← split_count k hp.out,Nat.cast_add]
  rw [one_mul,mul_one] at h
  linarith

end Sampling
end MRField
#print axioms MRField.Sampling.upper
