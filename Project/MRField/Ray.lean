import MRField.Conductor
import OAI.NumberTheory.Transcendence.Arith.CFT.Dual
import OAI.NumberTheory.Transcendence.Arith.CFT.HeckeFinite
import OAI.NumberTheory.Transcendence.Arith.Adele.Ideal
import OAI.NumberTheory.Transcendence.Arith.Place.Log

/-!
# Finiteness of all the conductor windows

We take the annihilator of principal ideles, n-th powers, and the units
outside a finite set of places. This works without requiring roots of
unity in the given field or a principal ideal hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Ray
open Place Idele
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

abbrev powers (G : Type) [CommGroup G] (n : ℕ) : Subgroup G := (powMonoidHom n).range
def ray (S : Set (Place K)) (n : ℕ) : Subgroup (Idele K) :=
  tail S ⊔ powers (Idele K) n ⊔ diag.range

theorem local_open (hn : n ≠ 0) (v : Place K) :
    IsOpen (powers v.Completionˣ n : Set v.Completionˣ) := by
  cases v with
  | inf v =>
    exact Subgroup.isOpen_mono (fun x hx => Infinity.exists_pow v x hx hn) (Infinity.isOpen_ker_sign v)
  | fin v => exact v.isOpen_pow_range hn

theorem block_open (hn : n ≠ 0) {S : Set (Place K)} (hs : S.Finite) :
    IsOpen (powers ((v : S) → v.val.Completionˣ) n : Set ((v : S) → v.val.Completionˣ)) := by
  have : Finite S := hs
  have e : powers ((v : S) → v.val.Completionˣ) n =
      Subgroup.pi Set.univ (fun v : S => powers v.val.Completionˣ n) := by
    ext
    simp [Subgroup.mem_pi, powers, MonoidHom.mem_range, funext_iff, Classical.skolem]
  rw [e]
  exact isOpen_set_pi Set.finite_univ fun v _ => local_open hn v.val

theorem open_ray (hn : n ≠ 0) {S : Set (Place K)} (hs : S.Finite) :
    IsOpen (ray S n : Set (Idele K)) := by
  let U := level S ⊓ (powers _ n).comap (block S)
  have op : IsOpen (U : Set (Idele K)) :=
    (isOpen_level S).inter ((block_open hn hs).preimage (continuous_block _))
  refine Subgroup.isOpen_mono ?_ op
  intro x hx
  apply (packs_block_mem hs (show tail S ≤ ray S n from le_sup_left.trans le_sup_left) hx.1).mp
  obtain ⟨a,ha⟩ : block S x ∈ powers _ n := hx.2
  rw [← show a ^ n = _ from ha, map_pow]
  exact Subgroup.mem_sup_left (Subgroup.mem_sup_right ⟨_,rfl⟩)

theorem membership (ψ : Hecke K) (S : Set (Place K)) :
    ψ ∈ Hecke.ann (ray S n) ↔ tail S ≤ ψ.ker ∧ ψ ^ n = 1 := by
  rw [Hecke.mem_ann,ray,sup_le_iff,sup_le_iff,and_iff_left ψ.le_ker_diag]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hi
    exact Hecke.ext (fun x => by
      rw [Hecke.pow_apply, ← map_pow]
      exact hi ⟨x,rfl⟩)
  · rintro h _ ⟨x,rfl⟩
    change ψ (x ^ n) = 1
    rw [map_pow, ← Hecke.pow_apply,h]
    rfl

theorem finite (hn : n ≠ 0) {S : Set (Place K)} (hs : S.Finite) :
    (Hecke.ann (ray S n) : Set (Hecke K)).Finite := by
  have op := open_ray hn hs
  have hd : diag.range ≤ ray S n := le_sup_right
  have hi := Idele.finiteIndex op hd
  exact Nat.finite_of_card_ne_zero (by
    change Nat.card ↥(Hecke.ann (ray S n)) ≠ 0
    rw [Hecke.card_ann op hd]
    exact hi.index_ne_zero)

def placesAt (K : Type) [Field K] [NumberField K] (X : ℕ) : Set (Place K) :=
  Set.range Place.inf ∪ Place.fin '' {v : FinPlace K | v.asIdeal.absNorm ≤ X}

theorem finite_support (hn : n ≠ 0) (K : Type) [Field K] [NumberField K] (X : ℕ) :
    {ψ : Hecke K | ψ ^ n = 1 ∧ Cond.size ψ ≤ X}.Finite := by
  have hs : (placesAt K X).Finite :=
    (Set.finite_range _).union ((Cond.finite_primes K X).image _)
  apply (finite hn hs).subset
  rintro ψ ⟨h,hx⟩
  apply (membership ψ _).mpr
  refine ⟨?_,h⟩
  rw [ψ.tail_le_ker_iff _ fun v => Or.inl ⟨v,rfl⟩]
  intro v hv
  by_contra hu
  exact hv (Or.inr ⟨v,(Cond.ram_bound ψ v ((Cond.mem_ram ψ v).mpr hu)).trans hx,rfl⟩)

end Ray
end MRField
#print axioms MRField.Ray.finite_support
