import MRField.Staged

/-! # Exact numbers of residual cocycles under a change of condition -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField.Ambient
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local Filter
open scoped Classical
variable {k M : Type} [Field k] [NumberField k] [AddCommGroup M]
  {ρ : DiscreteAction (SAV.GK k) M} {B : AddSubgroup M}
  {P : Nat.Primes → Prop} {z : SAV.GK k → M}
variable {C : (v : Marked) → AddSubgroup (groupAt k v → M)}
  {s : Finset Marked} {v : Marked}

open Isogeny.Kernel

abbrev seen (k : Type) [Field k] [NumberField k] {M : Type} [AddCommGroup M]
    (v : Marked) (Z : AddSubgroup (SAV.GK k → M)) : AddSubgroup (groupAt k v → M) :=
  Z.map (loc k M v)

theorem at_site (hv : v ∈ s) : seen k v (staged ρ B P C s) ≤ C v := by
  rintro _ ⟨z,hz,rfl⟩
  exact hz.2.2.1 _ hv

theorem sub_finite {X : Type} [AddCommGroup X] {S T : AddSubgroup X} [Finite T]
    (h : S ≤ T) : Finite S :=
  Finite.of_injective (Set.inclusion h) (Set.inclusion_injective _)

theorem sub_card {X : Type} [AddCommGroup X] {S T : AddSubgroup X} [Finite T]
    (h : S ≤ T) : Nat.card S ≤ Nat.card T :=
  Nat.card_le_card_of_injective (Set.inclusion h) (Set.inclusion_injective _)

variable (hu : unramified ρ B P)
include hu

theorem counts_step :
    Nat.card (staged ρ B P C (insert v s)) * Nat.card (seen k v (staged ρ B P C s)) =
    Nat.card (staged ρ B P C s) * Nat.card (seen k v (staged ρ B P C (insert v s))) := by
  rw [← card_image (staged ρ B P C (insert v s)) (loc k M v),
    same_zero hu,← card_image (staged ρ B P C s) (loc k M v)]
  exact mul_right_comm _ _ _

theorem step_finite [Finite (staged ρ B P C s)] [Finite (C v)] :
    Finite (staged ρ B P C (insert v s)) := by
  have := sub_finite (show (loc k M v).ker ⊓ staged ρ B P C s ≤ staged ρ B P C s from
    inf_le_right)
  have := sub_finite (at_site (ρ := ρ) (B := B) (P := P) (C := C)
    (Finset.mem_insert_self v s))
  apply Nat.finite_of_card_ne_zero
  rw [← card_image (staged ρ B P C (insert v s)) (loc k M v),same_zero hu]
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

theorem step_bound [Finite (staged ρ B P C s)] [Finite (C v)] :
    Nat.card (staged ρ B P C (insert v s)) ≤ Nat.card (staged ρ B P C s) * Nat.card (C v) := by
  have h := card_image (staged ρ B P C s) (loc k M v)
  rw [← card_image (staged ρ B P C (insert v s)) (loc k M v),same_zero hu]
  exact Nat.mul_le_mul (Nat.le_of_dvd Nat.card_pos ⟨_,h.symm⟩)
    (sub_card (at_site (Finset.mem_insert_self _ _)))

variable [Finite B] (hP : ∀ᶠ r in cofinite, P r)
include hP

theorem staged_finite (hc : ∀ v ∈ s, Finite (C v)) : Finite (staged ρ B P C s) := by
  induction s using Finset.induction_on with
  | empty => rw [staged_empty]; exact finite_fixed ρ B P hP
  | @insert v s hv ih =>
    have := hc v (Finset.mem_insert_self v s)
    have := ih fun w hw => hc _ (Finset.mem_insert_of_mem hw)
    exact step_finite hu

theorem staged_bound (hc : ∀ v ∈ s, Finite (C v)) :
    Nat.card (staged ρ B P C s) ≤ Nat.card (fixedPool ρ B P) * ∏ v ∈ s, Nat.card (C v) := by
  induction s using Finset.induction_on with
  | empty => simp [staged_empty]
  | @insert v s hv ih =>
    have := hc v (Finset.mem_insert_self v s)
    have h : ∀ w ∈ s, Finite (C w) := fun w hw => hc _ (Finset.mem_insert_of_mem hw)
    have := staged_finite hu hP h
    rw [Finset.prod_insert hv,mul_comm (Nat.card (C v)),← mul_assoc]
    exact (step_bound hu).trans (Nat.mul_le_mul_right _ (ih h))

end MRField.Ambient
#print axioms MRField.Ambient.counts_step
#print axioms MRField.Ambient.staged_bound
