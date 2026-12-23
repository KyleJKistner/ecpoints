import MRField.Assemble

/-!
# A fixed finite factor times all supported local words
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

open Ray
variable [NeZero n]

def samples (S : Finset (FinPlace K)) (n : ℕ) [NeZero n] (X : ℝ) :
    Set (Hecke K × Packet n K) :=
  allowed S n ×ˢ (Euler.words q (Letter n) (domain S X) X : Set (Packet n K))

theorem samples_finite (S : Finset (FinPlace K)) (n : ℕ) [NeZero n] (X : ℝ) :
    (samples S n X).Finite :=
  (allowed_finite S (NeZero.ne n)).prod (Finset.finite_toSet _)

theorem samples_card (S : Finset (FinPlace K)) (n : ℕ) [NeZero n] (X : ℝ) :
    ((samples S n X).ncard : ℝ) = (allowed S n).ncard * Euler.mass q (w n) (domain S X) X := by
  rw [samples,Set.ncard_prod,Nat.cast_mul,Set.ncard_coe_finset]
  exact congrArg _ (Euler.count_exact q (domain S X) X (w := w n) (L := Letter n)
    (fun v _ => letters v))

theorem samples_out {X : ℝ} {z : Hecke K × Packet n K} (h : z ∈ samples S n X) :
    Disjoint z.2.1 S :=
  Disjoint.mono_left (Euler.mem_window.mp (Euler.mem_words.mp h.2)).1 (out S X)

theorem no_duplicates (s : Section S n) (X : ℝ) : Set.InjOn s.assemble (samples S n X) :=
  s.injective fun _ h =>
    Disjoint.mono_left (Euler.mem_window.mp (Euler.mem_words.mp h)).1 (out S X)

theorem subset_samples (s : Section S n) (hs : Regular n S) {X : ℕ}
    {Y : ℝ} (h : (X:ℝ) ≤ Y) :
    characters K n X ⊆ s.assemble '' samples S n Y := by
  rw [samples,s.image (out S Y)]
  rintro ψ ⟨hψ,hx⟩
  obtain ⟨B,_,hb⟩ := cutoff hs (NeZero.ne n)
  have he : Euler.val q (Cond.ram ψ \ S) ≤ Y := by
    rw [← support_norm]
    exact (Nat.cast_le.mpr ((hb ψ hψ).1.trans hx)).trans h
  have hD := full S ((Nat.cast_nonneg X).trans h)
  refine Set.mem_iUnion₂.mpr ⟨Cond.ram ψ \ S,?_,hψ,rfl⟩
  exact Euler.mem_window.mpr ⟨fun v hv => hD v (mem_sdiff.mp hv).2
    ((Euler.val_mem (fun w => (large w).le) hv).trans he),he⟩

theorem size_bound (s : Section S n) (hs : Regular n S) {X : ℕ}
    {Y : ℝ} (h : (X:ℝ) ≤ Y) (P : Hecke K → Prop) :
    {ψ ∈ characters K n X | P ψ}.ncard ≤ {z ∈ samples S n Y | P (s.assemble z)}.ncard := by
  have hf := (samples_finite S n Y).sep (fun z => P (s.assemble z))
  refine le_trans (Set.ncard_le_ncard ?_ (hf.image s.assemble)) (Set.ncard_image_le hf)
  rintro ψ ⟨hψ,hp⟩
  obtain ⟨z,hz,rfl⟩ := subset_samples s hs h hψ
  exact ⟨z,⟨hz,hp⟩,rfl⟩

theorem support_event (S : Finset (FinPlace K)) (n : ℕ) [NeZero n] (X : ℝ)
    (P : Packet n K → Prop) [DecidablePred P] :
    ({z ∈ samples S n X | P z.2}.ncard : ℝ) = (allowed S n).ncard *
      Euler.size ((Euler.words q (Letter n) (domain S X) X).filter P) := by
  have he : {z ∈ samples S n X | P z.2} = allowed S n ×ˢ
      (↑((Euler.words q (Letter n) (domain S X) X).filter P) : Set (Packet n K)) := by
    ext z
    simp only [samples,Set.mem_ofPred_eq,Set.mem_prod,mem_coe,mem_filter,and_assoc]
  rw [he,Set.ncard_prod,Nat.cast_mul,Set.ncard_coe_finset,Euler.size]

end Primes
end MRField
#print axioms MRField.Primes.size_bound
#print axioms MRField.Primes.no_duplicates
