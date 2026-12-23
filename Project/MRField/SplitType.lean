import MRField.Configured
import MRField.SlotScale
import MRField.StrongFailure
import MRField.LabelFormula

/-!
# A type with a distinguished split class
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

abbrev Kind (A : Type) := Option (Bool × A)

def split (z : Kind A) := z = none

def kind (s : Setup h n) (c : Atom K n → A) (x : Atom K n) : Kind A :=
  if preferred n (inc h) x.1 x.2 then none else some (decide (x.1.f = 1),c x)

theorem kind_iff (x : Atom K n) :
    kind s c x = none ↔ preferred n (inc h) x.1 x.2 := by
  rw [kind]
  split <;> simp_all

theorem reads : readout (kind s c) split (inc h) := fun _ => kind_iff _ _

theorem degree (x y : Atom K n) (he : kind s c x = kind s c y)
    (hx : x.1.f = 1) : y.1.f = 1 := by
  by_cases hy : preferred n (inc h) y.1 y.2
  · obtain ⟨w,hw,hd⟩ := hy.1
    rw [← hw]
    exact Primes.downstairs _ _ hd
  have hx' : ¬ preferred n (inc h) x.1 x.2 := fun ht =>
    hy ((kind_iff s y).mp (he.symm.trans ((kind_iff s x).mpr ht)))
  rw [kind,kind,ite_eq_right hx',ite_eq_right hy] at he
  have hh := (Prod.mk.inj (Option.some.inj he)).1
  simpa [hx] using hh

variable {s}
theorem kind_at {w : Atom K n} (hu : 0 < U)
    (hw : tag (kind s c) U i w = Sum.inr (j,none)) :
    U < q w.1 ∧ bin U i (q w.1) = j ∧ preferred n (inc h) w.1 w.2 := by
  obtain ⟨ha,hb,hc⟩ := (options _ hu _ _ _ _).mp hw
  obtain ⟨ha',hb'⟩ := (bin_iff hu).mpr ⟨ha,hb⟩
  exact ⟨ha',hb',(kind_iff s _).mp hc⟩

theorem separated (hu : 0 < U)
    (ho : Other s.S t U X i j)
    (w : Opening (kind s c) s.S U i j none) (d : I) : w.val.1 ≠ t d := by
  obtain ⟨hx,hj,⟨⟨u,he,hd⟩,_⟩⟩ := kind_at hu w.prop.1
  have h₀ : w.val.1.f = 1 := he ▸ Primes.downstairs _ _ hd
  exact fun e => ho.distinct h₀ hx hj d (congrArg FinPlace.resPrime e.symm)

theorem read_at (hu : 0 < U)
    (ho : Other s.S t U X i j) (ha : ∀ d, Pole s.S (t d) (α d))
    (w : Opening (kind s c) s.S U i j none) :
    values (atSlot n α w) = letterValues α w.val := by
  have hw := (kind_at hu w.prop.1).2.2
  exact actual _ hw.2 fun d => (ha d).away _ w.prop.2 (separated hu ho w d)

theorem transfer_label (hn : 1 < n) (hu : 0 < U)
    (ho : Other s.S t U X i j) (ha : ∀ d, Pole s.S (t d) (α d))
    (w : Opening (kind s c) s.S U i j none) (d : I) :
    label (t d) (α d) (s.s.lift w.val.1 w.val.2) = (values (atSlot n α w) d)⁻¹ := by
  have hw := (kind_at hu w.prop.1).2.2
  rw [label_inv,cross_apply _ (ho.out d) (ha d) w.prop.2,
    s.trivial hn w.prop.2 w.val.2 hw,cross,ite_eq_right (separated hu ho w d),
    one_mul,read_at hu ho ha w]
  rfl

theorem law (hn : 1 < n) (hs : Scale s.S L n U X a i)
    [Fintype (Opening (kind s c) s.S U i j none)] (ho : Other s.S t U X i j)
    (hI : (Fintype.card I:ℝ) ≤ a*i) (ha : ∀ d, Pole s.S (t d) (α d)) :
    letI := incAlg h
    Law (atSlot n α : Opening (kind s c) s.S U i j none → _) (endpt U i j)
      (width i) (coefficient K L I n) := by
  letI := incAlg h
  haveI := s.gal
  haveI := galoisRel h
  exact at_scale s.primitive hn (dvd_refl n) s.safe s.fixed.regular.tame hs
    (kind_iff s) ho hI ha

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.law
#print axioms MRField.Auxiliary.transfer_label
