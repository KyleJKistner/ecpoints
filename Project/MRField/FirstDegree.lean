import MRField.Discard

/-!
# Degree one for every variable prime in a selected product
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

def RecordsDegree (c : Atom (Arch.number k) n → A) :=
  ∀ x y, c x = c y → x.1.f = 1 → y.1.f = 1

def SimplePlaces (c : Atom (Arch.number k) n → A) (S : Finset (FinPlace (Arch.number k)))
    (U : ℝ) (i : ℕ) (T : Finset (Key (Arch.number k) n A)) :=
  ∀ t : T, ∀ w : Word.option (tag c U i) (good S) t.val, U < q w.val.1 → w.val.1.f = 1

theorem inherit_degree (hr : RecordsDegree c)
    {z : Trial k n} (h : z ∈ chamber c S U i ν T)
    (hn : ¬ hits (higher U) z.2.1) : SimplePlaces c S U i T := by
  intro t w hu
  have ht : tag c U i w.val ∈ Word.key (tag c U i) z.2 := by
    rw [w.prop.1,h.2.1]
    exact t.prop
  obtain ⟨y,hy,he⟩ := (Word.mem_key _).mp ht
  rw [tag,tag,ite_eq_left hu] at he
  split at he
  · rename_i h₁
    have he' := (Prod.mk.inj (Sum.inr.inj he)).2
    exact hr _ _ he' (Classical.byContradiction fun hf =>
      hn ⟨_,Word.supp _ _ hy,h₁,hf⟩)
  · contradiction

def StrongBox (c : Atom (Arch.number k) n → A) (P : A → Prop)
    (s : Section S n) (E : Character k → Prop)
    (x B : ℕ) (H a b : ℝ) (J : ℕ) (ε : ℝ) : Prop :=
  let i := steps H B x
  let U := threshold H i J
  ∃ ν ∈ allowed S n, ∃ T, ∃ hr : Ready P U x a b i J T,
    SimplePlaces c S U i T ∧
    (∀ t : T, Nonempty (Word.option (tag c U i) (good S) t.val) ∧
      Finite (Word.option (tag c U i) (good S) t.val)) ∧
    ε * Nat.card (Box c S U i T) <
      (Nat.card {z : Box c S U i T // target s E x (realize c S U i ν hr.uniq z).val} : ℝ)

theorem lifted (he : 0 < ε) (hr : RecordsDegree c) (hH : 2 ≤ H) (s : Section S n)
    (E : Character k → Prop) (hν : ν ∈ allowed S n)
    (ht : Ready P (threshold H (steps H B x) J) x a b (steps H B x) J T)
    (h : let i := steps H B x
         let U := threshold H i J
         ε * (chamber c S U i ν T).ncard <
          ({w ∈ chamber c S U i ν T | target s E x w ∧ ¬ hits (higher U) w.2.1}.ncard : ℝ)) :
    StrongBox c P s E x B H a b J ε := by
  let i := steps H B x
  let U := threshold H i J
  let D := chamber c S U i ν T
  let R := {w ∈ D | target s E x w ∧ ¬ hits (higher U) w.2.1}
  have hr' : 0 < R.ncard :=
    Nat.cast_pos.mp (lt_of_le_of_lt (mul_nonneg he.le (Nat.cast_nonneg _)) h)
  obtain ⟨w,hw⟩ := Set.nonempty_of_ncard_ne_zero hr'.ne'
  have hs := inherit_degree hr hw.1 hw.2.2
  have hf := compact_box (c := c) (threshold_pos hH i J) hν ht
  have z := (realize c S U i ν ht.uniq).symm ⟨w,hw.1⟩
  refine ⟨ν,hν,T,ht,hs,available hf z,?_⟩
  rw [realize_test,(Nat.card_congr (realize c S U i ν ht.uniq)),Nat.card_coe_set_eq]
  have hd : D.Finite :=
    ((samples_finite S n (2*x)).sep _).subset (sub_chamber (threshold_pos hH i J) hν ht)
  exact lt_of_lt_of_le h (Nat.cast_le.mpr (Set.ncard_le_ncard
    (show R ⊆ {w ∈ D | target s E x w} from fun _ hw => ⟨hw.1,hw.2.1⟩) (hd.sep _)))

end Sampling
end MRField
#print axioms MRField.Sampling.lifted
