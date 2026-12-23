import MRField.SlotLaw
import OAI.NumberTheory.Transcendence.Arith.Place.QBot

/-!
# Uniform analytic parameters for every actual slot and every list of old places
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sites
open Local Prime.PIT Place Primes Finset Ray
variable {K : Type} [Field K] [NumberField K]
  {L : IntermediateField ℚ ℂ} [NumberField L] [Algebra K L] [IsGalois K L]
  {v : FinPlace K} {r : Nat.Primes} {w : FinPlace L}

open Symbols Frobenius CyclicTests Real
open OAI.NumberTheory.RankCircuits.PNT
variable {I : Type} [Fintype I] {m n : ℕ} [NeZero m] [NeZero n]
  {ζ : L} {S : Finset (FinPlace K)} {t : I → FinPlace K} {α : I → Kˣ}
  {R : Finset Nat.Primes} {u z Y δ : ℝ}


open Primes.Cells Euler
variable {A : Type} {c : Atom K m → A} {U : ℝ} {i j : ℕ} {b : A}

variable {X a₀ b₀ : ℝ} {J : ℕ} {P : A → Prop} {T : Finset (Key K m A)}

variable {H W : ℝ} {B x : ℕ}

open Sampling
variable [Fintype (Opening c S U i j b)]

def Wide (L : IntermediateField ℚ ℂ) [NumberField L] (n : ℕ) [NeZero n]
    (H : ℝ) (J : ℕ) := ∀ W : ℝ, 2 ≤ W → ∀ᶠ i in atTop, Estimate L n H W J i

structure Scale (S : Finset (FinPlace K)) (L : IntermediateField ℚ ℂ) [NumberField L]
    (n : ℕ) [NeZero n] (U X a : ℝ) (i : ℕ) : Prop where
  lower : 1 ≤ U
  enough : ∀ v ∈ S, (v.resPrime.val : ℝ) ≤ U
  targets : ∃ (H W : ℝ) (J : ℕ), edge H (i/J) ≤ U ∧ Estimate L n H W J i ∧
    ∀ (I : Type) [Fintype I] (t : I → FinPlace K), (Fintype.card I:ℝ) ≤ a*i →
      (∀ d, q (t d) ≤ 2*X) →
      (Fintype.card (GroupOf I n) : ℝ) ≤ W^i ∧
        primeCost (exclude S t ∅) ≤ W^i ∧ ((exclude S t ∅).card:ℝ) ≤ W^i

theorem scales (S : Finset (FinPlace K)) (hh : 2 ≤ H) (hj : 0 < J)
    (hB : 0 < B) (ha : 0 < a₀) (he : Wide L n H J) :
    ∀ᶠ x : ℕ in atTop, Scale S L n (threshold H (steps H B x) J) x a₀ (steps H B x) := by
  let W := max (max 2 ((S.card:ℝ)+a₀)) (max (4*log H) ((n:ℝ)^⌈a₀⌉₊))
  have hw : 2 ≤ W := le_max_of_le_left (le_max_left ..)
  have hw₁ : ((∅ : Finset Nat.Primes).card:ℝ) + (S.card:ℝ) + a₀ ≤ W := by
    simp only [card_empty,Nat.cast_zero,zero_add]
    exact le_max_of_le_left (le_max_right ..)
  have hw₂ : 4*log H ≤ W := le_max_of_le_right (le_max_left ..)
  have hw₃ : (n:ℝ)^⌈a₀⌉₊ ≤ W := le_max_of_le_right (le_max_right ..)
  have hE := he (W^4) (hw.trans (le_self_pow₀ (one_lt_two.trans_le hw).le (by decide)))
  have hg := growing hh hB
  have hl := one_lt_two.trans_le hh
  have ht : Tendsto (fun i => threshold H i J) atTop atTop :=
    (edge_unbounded hl).comp (quotient_grows hj)
  have hs : ∀ᶠ i : ℕ in atTop, ∀ v ∈ S, (v.resPrime.val:ℝ) ≤ threshold H i J :=
    (eventually_all_finset _).mpr fun v _ => ht.eventually (eventually_ge_atTop _)
  filter_upwards [hg.eventually hs,hg.eventually hE,hg.eventually (eventually_ge_atTop 1),
    hg.eventually ((edge_unbounded hl).eventually (eventually_ge_atTop (2*(B:ℝ))))] with x hs' he' hi hc
  let i := steps H B x
  have hq : 2 * (x:ℝ) ≤ edge H (i+2) :=
    scaled_cap hh hB (hc.trans ((edge_strict hl).monotone (Nat.le_succ i))) rfl
  refine ⟨hl.le.trans (edge_ge hl.le _),hs',H,W^4,J,le_rfl,he',?_⟩
  intro I _ t ht hd
  refine cost_caps hh ha hw hw₁ hw₂ hw₃ hi ?_ ht
  intro r hr
  simp only [exclude,empty_union,mem_union,mem_image] at hr
  rcases hr with ⟨v,hv,rfl⟩|⟨d,_,rfl⟩
  · exact (hs' v hv).trans ((edge_strict hl).monotone
      ((Nat.div_le_self i J).trans (Nat.le_add_right i 2)))
  · exact (q_base _).trans ((hd d).trans hq)

theorem safety (t : I → FinPlace K)
    (hv : ∀ v ∉ S, Clear L v.resPrime) (ht : ∀ v ∉ S, ¬ v.resPrime.val ∣ n) :
    ∀ r ∉ exclude S t ∅, Safe S t L n r := by
  intro r hr
  have hs (v : FinPlace K) (h : v ∈ S) : v.resPrime ≠ r :=
    fun e => hr (e ▸ reserve (t := t) v h)
  obtain ⟨v,rfl⟩ := FinPlace.resPrime_surjective (K := K) r
  have h : v ∉ S := fun e => hs _ e rfl
  refine ⟨hv _ h,ht _ h,hs,fun d hd => hr ?_⟩
  exact mem_union_right _ (mem_image.mpr ⟨d,mem_univ _,hd⟩)

theorem at_scale (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (hv : ∀ v ∉ S, Clear L v.resPrime) (ht : ∀ v ∉ S, ¬ v.resPrime.val ∣ n)
    (hs : Scale S L n U X a₀ i)
    (hb : ∀ a, c a = b ↔ cleanLetter L n a)
    (h : Other S t U X i j) (hI : (Fintype.card I:ℝ) ≤ a₀*i)
    (ha : ∀ d, Pole S (t d) (α d)) :
    Law (atSlot n α : Opening c S U i j b → _) (endpt U i j) (width i)
      (coefficient K L I n) := by
  obtain ⟨H,W,J,hy,he,hg⟩ := hs.targets
  obtain ⟨hg₁,hg₂,hg₃⟩ := hg I t hI h.small
  have hu := zero_lt_one.trans_le hs.lower
  apply option_law hζ hn hd (safety t hv ht) ha hu hb (reserve (t := t)) _ h.inj h.out
    (fun d => hv _ (h.out d)) hg₁ hg₂ hg₃ hy he
  exact fun a e _ => h.free hu (by simp) hs.enough hb a e

end Sites
end MRField
#print axioms MRField.Sites.at_scale
#print axioms MRField.Sites.scales
