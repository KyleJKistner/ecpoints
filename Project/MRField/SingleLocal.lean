import MRField.SplitType

/-!
# Full local components of the single-prime factors

A marking in a split position contributes the trivial character on
the whole reserve, including the archimedean places. At any other
old place its local character is determined by the outgoing symbol.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical


namespace Auxiliary
open Local Place Finset IntermediateField Frobenius
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n : ℕ} [NeZero n] {F : Finset Kˣ} {r : Nat.Primes}

variable {ζ : L} {S : Finset (FinPlace K)} {u : Set Nat.Primes}
open Ray

open Primes Prime.PIT
variable {h : K ≤ L} {v : FinPlace K}

open Primes.Cells Sites Euler Ray Symbols
variable {A : Type} (s : Setup h n) {c : Atom K n → A}
  {U X a b : ℝ} {i j J : ℕ} {I : Type} [Fintype I]
  {t : I → FinPlace K} {α : I → Kˣ}

variable {s} {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {R : Finset Nat.Primes} {C : ℝ} {ρ : GK L →* G}


def factor (s : Setup h n) (w : Atom K n) := s.s.lift w.1 w.2

theorem reserved (hn : 1 < n) (hu : 0 < U) (w : Opening (kind s c) s.S U i j none)
    (v : Place K) (hv : v ∈ region s.S) : (factor s w.val).component v = 1 := by
  apply CFT.Char.ext
  intro x
  change factor s w.val (Idele.single v x) = 1
  rw [← part_apply hv]
  exact s.trivial hn w.prop.2 _ (kind_at hu w.prop.1).2.2 _

theorem elsewhere (w : Atom K n) (hw : w.1 ∉ s.S)
    (hv : v ∉ s.S) (hne : w.1 ≠ v) : (factor s w).Unramified v := by
  by_contra hu
  have hh := (s.s.ok w.1 hw w.2).1.2 ((Cond.mem_ram _ _).mpr hu)
  exact hne ((mem_insert.mp hh).resolve_right hv).symm

theorem euler_at (hn : 1 < n) (hu : 0 < U)
    (ho : Other s.S t U X i j) (ha : ∀ u, Pole s.S (t u) (α u))
    (w : Opening (kind s c) s.S U i j none) (u : I) :
    (factor s w.val).euler (t u) = (values (atSlot n α w) u)⁻¹ := by
  have hQ := elsewhere (s := s) w.val w.prop.2 (ho.out u) (separated hu ho w u)
  have hh := transfer_label hn hu ho ha w u
  change label (t u) (α u) (factor s w.val) = _ at hh
  rw [label_apply,hQ.component_eq,(ha u).normalized,zpow_one] at hh
  exact hh

theorem local_at (hn : 1 < n) (hu : 0 < U)
    (ho : Other s.S t U X i j) (ha : ∀ u, Pole s.S (t u) (α u))
    (w : Opening (kind s c) s.S U i j none) (u : I) (x : (t u).place.Completionˣ) :
    (factor s w.val).component (t u).place x =
      ((values (atSlot n α w) u)⁻¹) ^ (t u).ord x := by
  have hQ := elsewhere (s := s) w.val w.prop.2 (ho.out u) (separated hu ho w u)
  rw [hQ.component_eq,euler_at hn hu ho ha w u]

theorem equal_at (hn : 1 < n) (hu : 0 < U)
    (ho : Other s.S t U X i j) (ha : ∀ u, Pole s.S (t u) (α u))
    (w w' : Opening (kind s c) s.S U i j none)
    (he : atSlot n α w = atSlot n α w') (u : I) :
    (factor s w.val).component (t u).place = (factor s w'.val).component (t u).place := by
  apply CFT.Char.ext
  intro x
  rw [local_at hn hu ho ha w u x,local_at hn hu ho ha w' u x,he]

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.local_at
