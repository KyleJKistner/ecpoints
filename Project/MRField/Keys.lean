import MRField.Cartesian
import MRField.Intervals

/-!
# Holding the small places fixed and grouping the others by norm and type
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

open Euler Ray

namespace Cells
variable {U X : ℝ} {i j : ℕ}
variable {A : Type}


abbrev Atom (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  Σ v : FinPlace K, Letter n v

abbrev Key (K : Type) [Field K] [NumberField K] (n : ℕ) (A : Type) :=
  Atom K n ⊕ (ℕ × A)

def tag (c : Atom K n → A) (U : ℝ) (i : ℕ) (a : Atom K n) : Key K n A :=
  if U < q a.1 then .inr (bin U i (q a.1),c a) else .inl a

def slot (t : Key K n A) : FinPlace K ⊕ ℕ := t.elim (fun a => .inl a.1) (fun j => .inr j.1)

def room (U : ℝ) (i : ℕ) (v : FinPlace K) : FinPlace K ⊕ ℕ :=
  if U < q v then .inr (bin U i (q v)) else .inl v

def value (U : ℝ) (i : ℕ) (t : Key K n A) :=
  t.elim (fun a => q a.1) (fun j => endpt U i (j.1+1))

def good (S : Finset (FinPlace K)) (a : Atom K n) := a.1 ∉ S

def simple (T : Finset (Key K n A)) := Set.InjOn slot (T : Set (Key K n A))

theorem tag_slot (c : Atom K n → A) (U : ℝ) (i : ℕ) (a : Atom K n) :
    slot (tag c U i a) = room U i a.1 := by
  rw [tag,room]
  split <;> rfl

theorem tag_value (c : Atom K n → A) (U : ℝ) (i : ℕ) (a : Atom K n) :
    value U i (tag c U i a) = charge U i a.1 := by
  rw [tag,charge]
  split <;> rfl

theorem no_collision (hu : 0 < U) (hu' : 1 ≤ width i * U)
    (s : Finset (FinPlace K)) (hc : ¬ PairEvent (near (width i)) s) :
    Set.InjOn (room (K := K) U i) s := by
  intro v hv w hw e
  rw [room,room] at e
  split at e <;> split at e
  · rename_i h₁ h₂
    exact separated hu hu' s hc ⟨hv,h₁⟩ ⟨hw,h₂⟩ (Sum.inr.inj e)
  · contradiction
  · contradiction
  · exact Sum.inl.inj e

variable (c : Atom K n → A)

theorem simple.separate (U : ℝ) (i : ℕ) (S : Finset (FinPlace K))
    {T : Finset (Key K n A)} (h : simple T) : Word.Separate (tag c U i) (good S) T := by
  intro a b _ _ ha hb he
  exact h ha hb (by rw [tag_slot,tag_slot,he])

theorem identifies {x : Packet n K} (h : Set.InjOn (room (K := K) U i) x.1) :
    Set.InjOn (tag c U i) (Word.graph x) ∧ simple (Word.key (tag c U i) x) := by
  have inj (a b : Atom K n) (ha : a ∈ Word.graph x) (hb : b ∈ Word.graph x)
      (he : slot (tag c U i a) = slot (tag c U i b)) : a = b :=
    Word.distinct x ha hb (h (Word.supp x a ha) (Word.supp x b hb)
      (by rwa [tag_slot,tag_slot] at he))
  constructor
  · exact fun a ha b hb he => inj a b ha hb (congrArg slot he)
  · intro u hu v hv he
    obtain ⟨a,ha,rfl⟩ := (Word.mem_key _).mp hu
    obtain ⟨b,hb,rfl⟩ := (Word.mem_key _).mp hv
    exact congrArg (tag c U i) (inj a b ha hb he)

theorem weight {x : Packet n K} (h : Set.InjOn (tag c U i) (Word.graph x)) :
    val (value U i) (Word.key (tag c U i) x) = val (charge U i) x.1 := by
  rw [Word.key_val _ h,← Word.value x (charge U i)]
  exact prod_congr rfl (fun a _ => tag_value _ _ _ a)

theorem independent (U : ℝ) (i : ℕ) (S : Finset (FinPlace K))
    {T : Finset (Key K n A)} (hs : simple T) :
    Nonempty (Word.Choices (tag c U i) (good S) T ≃
      {x : Packet n K // Word.Frame (tag c U i) (good S) T x}) :=
  ⟨Word.product (hs.separate c U i S)⟩

end Cells
end Primes
end MRField
#print axioms MRField.Primes.Cells.independent
