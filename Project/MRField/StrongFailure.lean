import MRField.FirstDegree
import MRField.Adapted

/-!
# A fixed character layer with all moving primes of absolute degree one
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

open SAV

theorem select_strong (hn : 1 < n) (hs : Regular n S)
    (hB : 0 < B) (hh : 2 ≤ H) (ha : 0 < a) (hb : 0 < b)
    (hc : readout c P f) (hd : RecordsDegree c) (s : Section S n) (E : Character k → Prop)
    (hj : 0 < J) (hr : 2*a ≤ b*J)
    (h : ¬ Tendsto (frequency f s E B H a b J) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ x : ℕ in atTop, StrongBox c P s E x B H a b J ε := by
  have hex : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ x : ℕ in atTop, ε < frequency f s E B H a b J x := by
    by_contra! hu
    refine h (tendsto_order.mpr ⟨fun y hy => Eventually.of_forall fun x =>
      hy.trans_le (by unfold frequency; positivity),fun y hy => ?_⟩)
    exact (hu _ (half_pos hy)).mono (fun x hx => hx.trans_lt (half_lt_self hy))
  obtain ⟨ε,he,hu⟩ := hex
  refine ⟨ε/2,half_pos he,?_⟩
  apply ((hu.and_eventually (retained hB hh ha hb hc s E hj hr)).and_eventually
    (rare hn hs hh hB hj (half_pos he))).mono
  rintro x ⟨⟨hx,hv⟩,ht⟩
  let R := exception S n B H J x
  let F := kept s E x (skip f S n B H a b J x)
  let U := threshold H (steps H B x) J
  have hf : F.Finite := (samples_finite S n x).sep _
  have hR : R.Finite := (samples_finite S n (2*x)).sep _
  have hc' (z) (hz : z ∈ F \ R) : target s E x z ∧ ¬ hits (higher U) z.2.1 :=
    ⟨hz.1.2.2,fun h => hz.2 ⟨widen hz.1.1,h⟩⟩
  obtain ⟨ν,hν,T,hT,hw⟩ := select (threshold_pos hh (steps H B x) J)
    (half_pos he).le (fun z => target s E x z ∧ ¬ hits (higher U) z.2.1)
    (fun z hz => hv z hz.1) hc' (remaining hf hR he ht hx)
  exact lifted (half_pos he) hd hh s E hν hT hw

theorem strong_failure (V : AbVar k) (f : Arch.number k →+* L)
    {ζ : L} (hz : IsPrimitiveRoot ζ (p^(m+1)))
    (hs : Regular (p^(m+1)) S) (h : ¬ QuestionA V p (m+1)) :
    ∃ l < m+1, ∃ (B : ℕ) (H a b : ℝ), 0 < B ∧ 2 ≤ H ∧ 0 < a ∧ 0 < b ∧
      ∀ (J : ℕ), 0 < J → 2*a ≤ b*J → ∀ (s : Section S (p^(m+1)))
        (A : Type) (c : Atom (Arch.number k) (p^(m+1)) → A) (P : A → Prop),
        readout c P f → RecordsDegree c → ∃ ε : ℝ, 0 < ε ∧
          ∃ᶠ x : ℕ in atTop, StrongBox c P s (atLayer V p l (m+1)) x B H a b J ε := by
  rw [kummer_criterion V p (Nat.succ_pos m)] at h
  push Not at h
  obtain ⟨l,hl,ht⟩ := h
  obtain ⟨B,H,a,b,hB,hH,ha,hb,hc⟩ := comparable f hz hs
  refine ⟨l,hl,B,H,a,b,hB,hH,ha,hb, fun J hj hr s A c P hp' hd => ?_⟩
  exact select_strong (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero m)) hs
    hB hH ha hb hp' hd s (atLayer V p l (m+1)) hj hr (mt (hc J hj s _).mpr ht)

end Sampling
end MRField
#print axioms MRField.Sampling.strong_failure
