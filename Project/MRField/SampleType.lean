import MRField.LayerEstimates

/-! # A uniform Galois reading for every nonfrozen code -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical
namespace Auxiliary
open Local Place Finset IntermediateField Frobenius Ray Primes
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n m : ℕ} [NeZero n] [NeZero m] {r : Nat.Primes}
open Primes.Cells Sites Euler Ray Symbols
variable {h : K ≤ L} {h' : K ≤ M} {s : Setup h m}
  {U X a : ℝ} {i j J : ℕ} {I : Type} [Fintype I] {t : I → FinPlace K}
open Prime.PIT CyclicTests
variable {Γ D : Type} [Group Γ] [Group D] {π : GK K →* Γ} {f : Γ →* D}
  {N : ℕ} [NeZero N] {R : Finset Nat.Primes}
variable {b : Kind ℕ} {cut : Bool} {ζ : M}
local notation "old" => exclude s.S t ∅

variable {p a₀ : ℕ} [hp : Fact p.Prime] {B : ℕ}
    {s₀ : Setup h (p^(a₀+1))}

theorem ordinary_letter (s : Setup h m) (x : Atom K m) {b : Bool × ℕ}
    (hd : x.1.f = 1) (hx : kind s byOrder x = some b) :
    b = (true,byOrder x) := by
  by_cases hw : Primes.preferred m (inc h) x.1 x.2
  · rw [kind,if_pos hw] at hx
    contradiction
  rw [kind,if_neg hw] at hx
  exact (Option.some.inj hx).symm.trans (congrArg (fun d => (d,byOrder x)) (decide_eq_true hd))

variable [Fintype Γ] [Fintype D]
local notation "W" => Opening (kind s₀ byOrder) s₀.S U i j b

theorem sample_type [Fintype W] [Nonempty W] (odd : 2 < p)
    (hd : ∀ x : W, x.val.1.f = 1)
    (hu : 1 ≤ U) (hs : ∀ v ∈ s₀.S, (v.resPrime.val : ℝ) ≤ U)
    (ho : Other s₀.S t U X i j) (ht : (Fintype.card I:ℝ) ≤ a*i)
    (hb : Estimates s₀ a U X i B) (hπ : Function.Surjective π)
    (he : (f.comp π).ker = GKrel K L) (hg : Nat.card Γ ≤ B)
    (hl : IsLocallyConstant π) (hq : Quiet π (exclude s₀.S t ∅)) :
    Nonempty (SampleLaw π f (8*width i) (fun x : W => primeElement x.val.1)) := by
  cases b with
  | none =>
    have := s₀.gal
    exact budget_layer (split_layer s₀) le_rfl (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero _))
      (dvd_refl _) s₀.primitive hu hs ho ht hb.big hb.main hπ he hg hl hq
  | some d =>
    have he' : ∃ n : ℕ, d = (true,n) ∧ 2 < n ∧ n ∣ p^(a₀+1) := by
      let x := Classical.choice (inferInstance :
        Nonempty (Opening (kind s₀ byOrder) s₀.S U i j (some d)))
      exact ⟨_,ordinary_letter s₀ x.val (hd x)
        ((options _ (zero_lt_one.trans_le hu) _ _ _ _).mp x.prop.1).2.2,
        high_order odd x.val.2,(order_bounds x.val.2).2⟩
    obtain ⟨n,rfl,h₁,h₂⟩ := he'
    have : NeZero n := ⟨by omega⟩
    obtain ⟨M,hM,h',hm,hgal,hker,hsuf,ζ,hζ⟩ := hb.other n h₁ h₂
    exact budget_layer (other_layer s₀ h' hker) hm (one_lt_two.trans h₁)
      h₂ hζ hu hs ho ht hb.big hsuf hπ he hg hl hq

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.sample_type
