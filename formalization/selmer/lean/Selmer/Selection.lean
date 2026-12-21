import Mathlib.Tactic.Convert
import Selmer.Sampling
import Selmer.Probe
import Selmer.GroupLaw
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic

/-!
# A finite prime-selection bound from endpoint class counts

The total group G records the test field M and all radicals. For the
scalar probes it is enough to count pairs (class in M, one scalar).
At omitted primes the denominator may use any compatible lift. The
separate numerator weights are zero there. The norm bounds used as
inputs are for individual endpoint counts, with no conditioning.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Selection
open scoped Classical
open Sampling Probe Fintype

variable {G M A B : Type*} {p k : ℕ}
variable [Fintype B] [DecidableEq B] [NeZero p]

abbrev Vec (B : Type*) (p k : ℕ) := B → ZMod (p ^ k)

def sign (t x : ZMod (p ^ k)) : ℚ :=
  (if x = 0 then 1 else 0) - (if x = t then 1 else 0)

def probes (hp : Irreducible p) (hk : 0 < k)
    (label : G → A) (code : G → Vec B p k) :
    Tests G A (A × ZMod (p^k)) (Vec B p k) (Vec B p k) where
  label := label
  code := code
  q u g := (label g, dot u (code g))
  read _ c := c.1
  kernel u c a := sign (target p k) (c.2 - dot u a)
  factor _ _ := rfl
  bounded := by
    intro u c a
    unfold sign
    split_ifs <;> apply abs_le.mpr <;> constructor <;> norm_num
  δ := by
    intro g a
    by_cases h : code g = a <;> simpa only [sign, dot_sub, sub_eq_zero, h, if_true, if_false] using
      orthogonality_cast ℚ hp hk (code g - a)

def uniform (G : Type*) [Fintype G] (_ : G) : ℚ := 1 / card G

variable [Fintype G]

theorem count_mass (P : G → Prop) :
    mass (uniform G) (fun g => if P g then 1 else 0) =
    (card {g // P g} : ℚ) / card G := by
  simp [mass, uniform, ← Finset.sum_filter, Fintype.card_subtype, div_eq_mul_inv]



/-- The two restriction homomorphisms on the compositum and the
conjugacy-class map on M. -/
structure Model (G M A B : Type*) [Group G] [Group M] (p k : ℕ) where
  hp : Irreducible p
  hk : 0 < k
  r : G →* M
  κ : G →* Multiplicative (Vec B p k)
  cl : M → A

namespace Model
variable [Group G] [Group M] (L : Model G M A B p k)

def tests := probes L.hp L.hk (fun g => L.cl (L.r g)) (fun g => (L.κ g).toAdd)

def condition (a : Vec B p k) (W : A → Prop) (g : G) :=
  L.κ g = Multiplicative.ofAdd a ∧ W (L.cl (L.r g))

def den (m : G → ℚ) (a : Vec B p k) (W : A → Prop) :=
  L.tests.sumOn m a W (fun _ => 1)

def frac (μ m : G → ℚ) (a : Vec B p k) (W : A → Prop) (f : A → ℚ) :=
  L.tests.sumOn μ a W f / L.den m a W

theorem count_den (a : Vec B p k) (W : A → Prop) :
    L.den (uniform G) a W = (card {g // L.condition a W g} : ℚ) / card G := by
  rw [← count_mass]
  unfold den Tests.sumOn
  apply congrArg (mass (uniform G))
  funext g
  by_cases hg : L.κ g = Multiplicative.ofAdd a
  · simp [Tests.draw, restrict, tests, probes, hg, condition]
  · have h : (L.κ g).toAdd ≠ a := fun he => hg (congrArg Multiplicative.ofAdd he)
    simp [Tests.draw, restrict, tests, probes, h, condition, hg]


def hit (E : A → Prop) (x : A) : ℚ := if E x then 1 else 0

theorem hit_bound (E : A → Prop) (x : A) : |hit E x| ≤ 1 := by
  unfold hit
  split <;> apply abs_le.mpr <;> constructor <;> norm_num

theorem hit_eq (μ : G → ℚ) (a : Vec B p k) (W E : A → Prop) :
    L.tests.sumOn μ a W (hit E) = L.den μ a (fun x => W x ∧ E x) := by
  unfold den Tests.sumOn
  apply congrArg (mass μ)
  funext g
  unfold Tests.draw restrict hit
  split_ifs <;> first | rfl | tauto

theorem frac_uniform (a : Vec B p k) (W E : A → Prop) :
    L.frac (uniform G) (uniform G) a W (hit E) =
      (card {g // L.condition a (fun x => W x ∧ E x) g} : ℚ) /
        card {g // L.condition a W g} := by
  unfold frac
  rw [L.hit_eq, L.count_den, L.count_den, div_div_div_cancel_right₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

section GroupPart
variable [Fintype M]

theorem prob (a : Vec B p k) (W E : A → Prop) {D : ℕ}
    (degree : card M ≤ D)
    (possible : ∃ g, L.condition a (fun x => W x ∧ E x) g) :
    1 / (D : ℚ) ≤ L.frac (uniform G) (uniform G) a W (hit E) := by
  rw [L.frac_uniform]
  convert GroupLaw.event_probability L.r L.κ (Multiplicative.ofAdd a)
    (fun m => W (L.cl m)) (fun m => E (L.cl m)) degree possible using 3 <;> congr 2 <;> exact Subsingleton.elim _ _


local instance vecFinite : Fintype (Multiplicative (Vec B p k)) :=
  Fintype.ofEquiv (Vec B p k) Multiplicative.ofAdd

theorem floor_den (a : Vec B p k) (W : A → Prop) {D : ℕ}
    (degree : card M ≤ D) (possible : ∃ g, L.condition a W g) :
    1 / ((D : ℚ) * ((p^k : ℕ) ^ card B : ℕ)) ≤ L.den (uniform G) a W := by
  rw [L.count_den]
  have size : card (Multiplicative (Vec B p k)) ≤ (p^k)^card B := by
    rw [card_congr Multiplicative.toAdd]
    simp [Vec, card_fun, ZMod.card]
  convert GroupLaw.denominator_probability L.r L.κ (Multiplicative.ofAdd a)
    (fun m => W (L.cl m)) degree size possible using 3; congr 2; exact Subsingleton.elim _ _


end GroupPart

/-- A rational majorant for the normalized error for one *unconditioned*
atom. The endpoint counts are before width or vector selection. -/
structure Interval where
  hi : ℚ
  lo : ℚ
  upper : ℚ
  lower : ℚ
  loss : ℚ
  grows : lo < hi

def Interval.error (I : Interval) := (I.upper + I.lower + I.loss)/(I.hi-I.lo)

def Raw (I : Interval) (m : G → ℚ) : Prop :=
  ∀ u c, Endpoints (atom m (L.tests.q u) c) (atom (uniform G) (L.tests.q u) c)
    I.hi I.lo I.upper I.lower I.loss

variable [Fintype A]

def error (A : Type*) [Fintype A] (p k : ℕ) (I : Interval) :=
  (card A * (p^k : ℕ) : ℕ) * I.error

theorem units (I : Interval) :
    (card (A × ZMod (p^k)) : ℚ) * I.error = error A p k I := by
  rw [error, card_prod, ZMod.card]

theorem from_endpoints {μ m : G → ℚ} {I : Interval}
    (hm : ∀ g, 0 ≤ μ g ∧ μ g ≤ m g)
    (hn : L.Raw I μ) (hd : L.Raw I m)
    (a : Vec B p k) (W : A → Prop) (f : A → ℚ) (hf : ∀ l, |f l| ≤ 1)
    (small : error A p k I < L.den (uniform G) a W) :
    0 < L.den m a W ∧
    |L.frac μ m a W f - L.frac (uniform G) (uniform G) a W f| ≤
      2 * error A p k I / L.den (uniform G) a W := by
  rw [← units] at small ⊢
  exact L.tests.conditional hm (fun u c => (hn u c).bound)
    (fun u c => (hd u c).bound) a W f hf small


end Model
end Selmer.Selection
#print axioms Selmer.Selection.Model.floor_den
#print axioms Selmer.Selection.Model.prob
#print axioms Selmer.Selection.Model.from_endpoints

