import MRField.Box
import MRField.LabelFormula

/-!
# Exact product formula on a box
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Euler.Word
open Finset
variable {V κ M : Type} {L : V → Type} [CommMonoid M]

theorem prod_graph (w : Word L) (f : (Σ v, L v) → M) :
    (∏ a ∈ graph w, f a) = ∏ t : w.1, f (atSite w t) := by
  rw [graph,prod_image (by
    intro x _ y _ he
    exact Subtype.ext (congrArg Sigma.fst he)),attach_eq_univ]

theorem prod_gather {tag : (Σ v, L v) → κ} {ok : (Σ v, L v) → Prop} {T : Finset κ}
    (z : Choices tag ok T) (f : (Σ v, L v) → M) :
    (∏ a ∈ gather z, f a) = ∏ t : T, f (z t).val := by
  rw [gather,prod_image (by
    intro t _ d _ he
    exact Subtype.ext ((z t).prop.1.symm.trans
      ((congrArg tag he).trans (z d).prop.1))),attach_eq_univ]

end Euler.Word

namespace Sampling
open Primes Ray Euler Primes.Cells Finset
variable {k : Type} [Field k] [NumberField k] {n : ℕ} [NeZero n]
  {A : Type} {c : Atom (Arch.number k) n → A} {U : ℝ} {i : ℕ}
  {T : Finset (Key (Arch.number k) n A)}
  {S : Finset (FinPlace (Arch.number k))} (s : Section S n)
  {ν : Hecke (Arch.number k)}

def single (x : Atom (Arch.number k) n) := s.lift x.1 x.2

theorem product_graph (w : Packet n (Arch.number k)) :
    s.combine w = ∏ a ∈ Word.graph w, single s a := by
  rw [Word.prod_graph]
  rfl

theorem product_assemble (hs : simple T) (z : Box c S U i T) :
    s.assemble (realize c S U i ν hs z).val =
      ν * ∏ t : T, single s (z t).val := by
  rw [Section.assemble,product_graph,realize_graph hs z,Word.prod_gather]
  rfl

def except (ν : Hecke (Arch.number k)) (z : Box c S U i T) (t : T) :=
  ν * ∏ d ∈ Finset.univ.erase t, single s (z d).val

theorem except_pow (hν : ν ∈ allowed S n) (z : Box c S U i T) (t : T) :
    except s ν z t ^ n = 1 := by
  rw [except,mul_pow,hν.1,one_mul,← prod_pow]
  exact prod_eq_one fun d _ => (s.ok _ (z d).prop.2 (z d).val.2).1.1

theorem product_update (hs : simple T) (z : Box c S U i T) (t : T)
    (w : Word.option (tag c U i) (good S) t.val) :
    s.assemble (realize c S U i ν hs (Function.update z t w)).val =
    except s ν z t * single s w.val := by
  rw [product_assemble,← prod_erase_mul _ _ (mem_univ t),Function.update_self,except,mul_assoc]
  congr 2
  refine prod_congr rfl fun d hd => ?_
  rw [Function.update_of_ne (mem_erase.mp hd).1]

theorem decode_update (hs : simple T) (z : Box c S U i T) (t : T)
    (w : Word.option (tag c U i) (good S) t.val) :
    decode s (realize c S U i ν hs (Function.update z t w)).val =
    (Arch.idele k).symm (except s ν z t) * (Arch.idele k).symm (single s w.val) := by
  rw [decode,product_update,map_mul]

end Sampling
end MRField
#print axioms MRField.Sampling.decode_update
