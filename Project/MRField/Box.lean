import MRField.SamplingCriterion

/-!
# The independent coordinates of a selected sample

Only the choice of its keys is shared by all tuples. There is no
conductor or global compatibility restriction on the product itself.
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

abbrev Box (c : Atom (Arch.number k) n → A)
    (S : Finset (FinPlace (Arch.number k))) (U : ℝ) (i : ℕ)
    (T : Finset (Key (Arch.number k) n A)) :=
  Word.Choices (tag c U i) (good S) T

def realize (c : Atom (Arch.number k) n → A)
    (S : Finset (FinPlace (Arch.number k))) (U : ℝ) (i : ℕ)
    (ν : Hecke (Arch.number k)) (hs : simple T) :
    Box c S U i T ≃ chamber c S U i ν T where
  toFun z := ⟨(ν,(Word.product (hs.separate c U i S) z).val),
    rfl,(Word.product (hs.separate c U i S) z).prop⟩
  invFun x := (Word.product (hs.separate c U i S)).symm ⟨x.val.2,x.prop.2⟩
  left_inv z := (Word.product (hs.separate c U i S)).left_inv z
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact x.prop.1.symm
    · exact congrArg Subtype.val ((Word.product (hs.separate c U i S)).right_inv
        ⟨x.val.2,x.prop.2⟩)

theorem realize_graph (hs : simple T) (z : Box c S U i T) :
    Word.graph (realize c S U i ν hs z).val.2 = Word.gather z :=
  Word.product_graph (hs.separate c U i S) z

theorem realize_test (hs : simple T) (test : Trial k n → Prop) :
    Nat.card {z : Box c S U i T // test (realize c S U i ν hs z).val} =
      {w ∈ chamber c S U i ν T | test w}.ncard := by
  let e := realize c S U i ν hs
  rw [← Nat.card_coe_set_eq]
  let d : {w : chamber c S U i ν T // test w.val} ≃
      {w ∈ chamber c S U i ν T | test w} :=
    { toFun := fun w => ⟨w.val.val,w.val.prop,w.prop⟩
      invFun := fun w => ⟨⟨w.val,w.prop.1⟩,w.prop.2⟩
      left_inv := fun w => rfl
      right_inv := fun w => rfl }
  exact Nat.card_congr ((e.subtypeEquiv (p := fun z => test (e z).val)
    (q := fun w => test w.val) (fun _ => Iff.rfl)).trans d)

theorem compact_box (hu : 0 < U)
    (hν : ν ∈ allowed S n) (hr : Ready P U X a b i J T) :
    Finite (Box c S U i T) := by
  have hD := (samples_finite S n (2*X)).sep (fun z => code c U i z = (ν,T))
  have hF : (chamber c S U i ν T).Finite := hD.subset (sub_chamber hu hν hr)
  have := hF.fintype
  exact Finite.of_injective _ (realize c S U i ν hr.uniq).injective

theorem available (hf : Finite (Box c S U i T)) (z : Box c S U i T) (t : T) :
    Nonempty (Word.option (tag c U i) (good S) t.val) ∧
      Finite (Word.option (tag c U i) (good S) t.val) := by
  refine ⟨⟨z t⟩,Finite.of_surjective (fun w : Box c S U i T => w t) ?_⟩
  intro x
  exact ⟨Function.update z t x,Function.update_self _ _ _⟩

end Sampling
end MRField
#print axioms MRField.Sampling.realize_test
