import MRField.TameSplit

/-! # All unfrozen slots are obtained from degree-one cyclotomic samples -/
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

def byOrder (x : Atom K m) : ℕ := orderOf x.2.val.val

def levelTag (h' : K ≤ M) (n : ℕ) (x : Atom K m) : Bool :=
  decide (aboveOne (inc h') x.1 ∧ byOrder x = n)

def excludeSplit (h : K ≤ L) (cut : Bool) (v : FinPlace K) :=
  cut = true → ¬ aboveOne (inc h) v

def layer (s : Setup h m) (h' : K ≤ M) (n : ℕ) (code : Kind ℕ) (cut : Bool) :=
  ∀ x : Atom K m, good s.S x → (kind s byOrder x = code ↔
    levelTag h' n x = true ∧ excludeSplit h cut x.1)

theorem level_read (h' : K ≤ M) (x : Atom K m) :
    levelTag h' n x = true ↔ aboveOne (inc h') x.1 ∧ byOrder x = n :=
  ⟨of_decide_eq_true,decide_eq_true⟩

theorem split_layer (s : Setup h m) : layer s h m none false := by
  intro x _
  rw [kind_iff,level_read]
  exact ⟨fun hh => ⟨hh,fun e => by contradiction⟩,fun hh => hh.1⟩

theorem other_layer (s : Setup h m) (h' : K ≤ M)
    (hm : GKrel K M = fixes n ({1} : Finset Kˣ)) :
    layer s h' n (some (true,n)) (decide (n = m)) := by
  intro x hx
  have hs (h₁ : x.1.f = 1) (h₂ : byOrder x = n) : aboveOne (inc h') x.1 :=
    splits_letter h' hm h₁ (s.fixed.regular.tame x.1 hx) _ h₂
  have hd : aboveOne (inc h') x.1 → x.1.f = 1 := by
    rintro ⟨w,hw,hf⟩
    rw [← hw]
    exact downstairs _ w hf
  rw [kind,level_read,excludeSplit,decide_eq_true_eq]
  by_cases hp : Primes.preferred m (inc h) x.1 x.2
  · rw [if_pos hp]
    refine iff_of_false (by simp) ?_
    rintro ⟨⟨_,he⟩,hh⟩
    exact hh (he.symm.trans hp.2) hp.1
  rw [if_neg hp,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨hd',he⟩
    exact ⟨⟨hs (of_decide_eq_true hd') he,he⟩,fun hnm ha => hp ⟨ha,he.trans hnm⟩⟩
  exact fun hw => ⟨decide_eq_true (hd hw.1.1),hw.1.2⟩

theorem layer.options_eq {b : Kind ℕ} {cut : Bool} (w : layer s h' n b cut)
    (hu : 0 < U) (x : Atom K m) (hx : good s.S x) :
    tag (kind s byOrder) U i x = Sum.inr (j,b) ↔
      tag (levelTag h' n) U i x = Sum.inr (j,true) ∧ excludeSplit h cut x.1 := by
  rw [options _ hu,options _ hu,w x hx]
  tauto

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.other_layer
#print axioms MRField.Auxiliary.layer.options_eq
