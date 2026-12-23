import MRField.Release.Selmer.Inflation
import Mathlib.Data.Nat.ModEq

/-!
# The scalar from two marks by global Brauer reciprocity

The local invariant convention sends an unramified character cupped
with the Kummer class of a uniformizer to its value at *arithmetic*
Frobenius. We prove the cochain reduction to the ordinary carry cocycle
to fix the order of this cup. A positive integer coprime to both marks
can have arbitrary prescribed unit readings of zero or one by CRT.
Reciprocity for these rational Kummer classes now computes the two
ramified invariants. The inputs never prescribe their values.

The arithmetic inputs are the unramified normalization of the Brauer
invariant (Milne, Class Field Theory, III §1), the zero sum of the
global invariants (VIII Theorem 4.2), and the compatibility of the
residue-symbol descriptions of the two marks with arithmetic Frobenius.
The local groups for the auxiliary rational Kummer classes may require
additional ramification outside the complex used in equation (6).
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Reciprocity
open Boundary Inflation

variable {R Γ S : Type*} [CommRing R] [Group Γ]

section Sign

variable {G C : Type*} [Group G] [CommGroup C]
  (L : G →* Monoid.End C) (α : C) (n : G → ℕ)

/-- α is a p-th root of a rational element, n lifts an additive
character. In multiplicative notation this is ψ(g) acting by the
corresponding exponent on gκ(h), for κ(h)=hα/α. -/
def symbol (g h : G) : C := (L g (L h α / α)) ^ n g

def coboundary (b : G → C) (g h : G) : C :=
  L g (b h) * b g / b (g*h)

/-- The positive carry sign for ψ cup κ. Reversing these factors would
negate the local invariant. -/
theorem symbol_carry {p : ℕ} (fixed : ∀ g, L g (α^p) = α^p) (carry : G → G → ℕ)
    (lift : ∀ g h, n g + n h = p * carry g h + n (g*h)) :
    (fun g h => symbol L α n g h *
      coboundary L (fun x => (L x α)^n x) g h) =
      fun g h => (α^p)^carry g h := by
  funext g h
  have act : L g (L h α) = L (g*h) α := by rw [map_mul]; rfl
  simp only [symbol, coboundary, map_div, map_pow, div_pow, act]
  rw [← mul_div_assoc, mul_comm ((L (g*h) α)^n h), ← mul_assoc, div_mul_cancel,
    ← pow_add, lift g h, pow_add, mul_div_cancel_right, pow_mul, ← map_pow, fixed]

end Sign


/-- At an unramified character the integral lift n factors through the
unramified quotient. Only the resulting carry rule is needed here.
An arithmetic realization takes C to be the multiplicative group of a
splitting field. The functions val and inv can be extended arbitrarily
off the fixed field and the p-torsion Brauer classes respectively, using
zero on noncycles and on other classes for inv. -/
structure Ordinary (R : Type*) [CommRing R] (p : ℕ) where
  G : Type
  [groupG : Group G]
  C : Type
  [groupC : CommGroup C]
  L : G →* Monoid.End C
  α : C
  fixed : ∀ g, L g (α^p) = α^p
  fr : G
  n : G → ℕ
  carry : G → G → ℕ
  lift : ∀ g h, n g + n h = p * carry g h + n (g*h)
  val : C → ℤ
  inv : (G → G → C) → R
  classes : ∀ z b, inv (fun g h => z g h * coboundary L b g h) = inv z
  norm : ∀ a, (∀ g, L g a = a) →
    inv (fun g h => a ^ carry g h) = (val a : R) * (n fr : R)

attribute [instance] Ordinary.groupG Ordinary.groupC

variable {p : ℕ}

namespace Ordinary

def cost (P : Ordinary R p) : R := P.inv (symbol P.L P.α P.n)

theorem unramified (P : Ordinary R p) :
    P.cost = (P.val (P.α^p) : R) * (P.n P.fr : R) := by
  rw [cost, ← P.classes _ (fun x => (P.L x P.α)^P.n x),
    symbol_carry P.L P.α P.n P.fixed P.carry P.lift, P.norm _ P.fixed]

end Ordinary

/-- An additive notation for the degree-p marking. Only its values
on rational integers prime to q matter. The residue symbol map on
the finite field surjects onto the p-th roots of unity. -/
structure Label (R : Type*) [CommRing R] where
  q : ℕ
  proper : q ≠ 1
  η : ℕ → R
  congr : ∀ {a b}, a ≡ b [MOD q] → η a = η b
  one : η 1 = 0
  mul : ∀ {a b}, a.Coprime q → b.Coprime q → η (a*b) = η a + η b
  generator : ∃ a : ℕ, a.Coprime q ∧ η a = 1

namespace Label
variable (X Y : Label R)

theorem crt (h : X.q.Coprime Y.q) :
    ∃ a : ℕ, 0 < a ∧ a.Coprime X.q ∧ a.Coprime Y.q ∧ X.η a = 1 ∧ Y.η a = 0 := by
  obtain ⟨b,hb,gen⟩ := X.generator
  obtain ⟨a,ha,ha'⟩ := Nat.chineseRemainder h b 1
  have h₁ : a.Coprime X.q := ha.gcd_eq.trans hb
  have h₂ : a.Coprime Y.q := ha'.gcd_eq.trans (Nat.coprime_one_left _)
  have pos : 0 < a :=
    Nat.pos_of_ne_zero (fun e => X.proper ((Nat.coprime_zero_left _).mp (e ▸ h₁)))
  exact ⟨a,pos,h₁,h₂,(X.congr ha).trans gen,(Y.congr ha').trans Y.one⟩

theorem power {a : ℕ} (ha : a.Coprime X.q) (n : ℕ) :
    X.η (a^n) = (n : R) * X.η a := by
  induction n with
  | zero => simp [X.one]
  | succ n ih =>
    rw [pow_succ, X.mul (ha.pow_left _) ha, ih, Nat.cast_succ, add_mul, one_mul]

theorem prod (s : Finset ℕ) (m : ℕ → ℕ) (h : ∀ r ∈ s, Nat.Coprime r X.q) :
    X.η (∏ r ∈ s, r ^ m r) = ∑ r ∈ s, (m r : R) * X.η r := by
  induction s using Finset.induction_on with
  | empty => simp [X.one]
  | @insert r s hr ih =>
    have hs (u : ℕ) (hu : u ∈ s) := h u (Finset.mem_insert_of_mem hu)
    have hprod : (∏ u ∈ s, u ^ m u).Coprime X.q :=
      Finset.prod_induction (fun u => u ^ m u) (fun a => a.Coprime X.q)
        (fun _ _ ha hb => (Nat.Coprime.mul_right (Nat.Coprime.symm ha) (Nat.Coprime.symm hb)).symm) (Nat.coprime_one_left _)
        (fun u hu => (hs u hu).pow_left _)
    have hc := h r (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hr, X.mul (hc.pow_left _) hprod, X.power hc, ih hs,
      Finset.sum_insert hr]

end Label


/-- The outside terms of the global formula for κ_a. The support can
include extra unramified places with multiplicity zero. The factorization
is that of the positive rational integer a. -/
structure Outside (p : ℕ) (X Y : Label R) (a : ℕ) where
  s : Finset ℕ
  m : ℕ → ℕ
  cost : ℕ → R
  product : a = ∏ r ∈ s, r ^ m r
  coprime : ∀ r ∈ s, Nat.Coprime r X.q ∧ Nat.Coprime r Y.q
  local_data : ∀ r ∈ s, ∃ P : Ordinary R p, cost r = P.cost ∧
    P.val (P.α ^ p) = (m r : ℤ) ∧ (P.n P.fr : R) = Y.η r - X.η r

theorem Outside.sum {X Y : Label R} {a : ℕ} (O : Outside p X Y a) :
    ∑ r ∈ O.s, O.cost r = Y.η a - X.η a := by
  have hy := Y.prod O.s O.m (fun r hr => (O.coprime r hr).2)
  have hx := X.prod O.s O.m (fun r hr => (O.coprime r hr).1)
  rw [← O.product] at hy hx
  rw [hy,hx, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  obtain ⟨P,vc,vm,vf⟩ := O.local_data r hr
  rw [vc, P.unramified, vm, Int.cast_natCast, vf, mul_sub]

variable {A : Sites Γ S} {χ : Γ →* R} {v : S}

/-- At a mark the Kummer cocycle of every positive integer a prime to q
is unramified and reads its residue symbol at arithmetic Frobenius.
The relevant finite quotient is chosen to include the unramified
degree-p quotient. -/
structure Mark (A : Sites Γ S) (χ : Γ →* R) (v : S) where
  label : Label R
  trivial : ∀ g, χ (A.loc v g) = 1
  generate : ∀ g, ∃ (n : ℕ) (s : A.D v), s ∈ A.inertia v ∧ g = A.fr v ^ n * s
  κ : ℕ → A.D v → R
  add : ∀ {a : ℕ}, a.Coprime label.q → ∀ x y, κ a (x*y) = κ a x + κ a y
  unit : ∀ {a : ℕ}, a.Coprime label.q → ∀ x ∈ A.inertia v, κ a x = 0
  frobenius : ∀ {a : ℕ}, a.Coprime label.q → κ a (A.fr v) = label.η a

namespace Mark

variable (Z : Mark A χ v)

def generator : Generator A R v where
  generate := Z.generate
  y := Z.κ Z.label.generator.choose
  add := Z.add Z.label.generator.choose_spec.1
  inert := Z.unit Z.label.generator.choose_spec.1
  fr := (Z.frobenius Z.label.generator.choose_spec.1).trans Z.label.generator.choose_spec.2

theorem multiple {a : ℕ} (ha : a.Coprime Z.label.q) :
    Z.κ a = fun s => Z.label.η a * Z.generator.y s := by
  let d : Direction (A.D v) R := ⟨Z.κ a,Z.add ha⟩
  exact (Z.generator.multiple d (Z.unit ha)).trans
    (by rw [show d.ψ (A.fr v) = _ from Z.frobenius ha])

end Mark


variable [DecidableEq S]
  {C₂ C₃ C₄ U₁ U₂ A₁ A₂ L₃ : Type*}
  [AddCommGroup C₂] [Module R C₂] [AddCommGroup C₃] [Module R C₃]
  [AddCommGroup C₄] [Module R C₄] [AddCommGroup U₁] [Module R U₁]
  [AddCommGroup U₂] [Module R U₂] [AddCommGroup A₁] [Module R A₁]
  [AddCommGroup A₂] [Module R A₂] [AddCommGroup L₃] [Module R L₃]
  {T : Trace.Scalar R C₂ C₃ C₄ U₁ U₂ A₁ A₂ L₃}
  (I : Maps A χ T) (inv : LinearMap.ker T.dL →ₗ[R] R) (d : Direction Γ R)

namespace Mark
variable (Z : Mark A χ v)

/-- The actual cochain ψ cup κ_a placed at a single mark. -/
def localCup (a : ℕ) : A.Local R :=
  Pi.single v (edge (A.atLocal d v) (χ.comp (A.loc v)) (Z.κ a))

theorem factor {a : ℕ} (ha : a.Coprime Z.label.q) :
    Z.localCup d a =
      Z.label.η a • (Z.generator.supported (A.atLocal d v) χ) := by
  funext w g h
  by_cases hw : w = v
  · subst w
    simp only [localCup, Generator.supported, Pi.single_eq_same, Pi.smul_apply,
      smul_eq_mul, edge, Z.multiple ha]
    ring
  · simp [localCup, Generator.supported, hw]

def cycle {a : ℕ} (ha : a.Coprime Z.label.q) : LinearMap.ker T.dL :=
  ⟨I.local₂ (Z.localCup d a), by
    rw [Z.factor d ha, map_smul]
    exact Submodule.smul_mem _ _ (I.edgeCycle Z.generator (A.atLocal d v) Z.trivial).property⟩

theorem read {a : ℕ} (ha : a.Coprime Z.label.q) :
    inv (Z.cycle I d ha) =
      Z.label.η a * inv (I.edgeCycle Z.generator (A.atLocal d v) Z.trivial) := by
  have hm : Z.cycle I d ha = Z.label.η a • I.edgeCycle Z.generator (A.atLocal d v) Z.trivial := by
    apply Subtype.ext
    change I.local₂ (Z.localCup d a) = Z.label.η a • I.local₂ _
    rw [Z.factor d ha, map_smul]
  rw [hm, map_smul, smul_eq_mul]

end Mark


variable (X : Mark A χ A.q₀) (Y : Mark A χ A.q₁)

/-- The Brauer sum for the global class ψ cup κ_a. All nonzero
contributions away from the marks must be represented by O. In
particular its support need not be contained in the previous set S.
The value of either ramified summand is left unspecified. -/
def Brauer (p : ℕ) : Prop :=
  ∀ (a : ℕ), 0 < a → ∀ (hx : a.Coprime X.label.q) (hy : a.Coprime Y.label.q),
    ∃ O : Outside p X.label Y.label a,
      inv (X.cycle I d hx) + inv (Y.cycle I d hy) + (∑ r ∈ O.s, O.cost r) = 0

theorem principal (data : Brauer I inv d X Y p)
    {a : ℕ} (ha : 0 < a) (hx : a.Coprime X.label.q) (hy : a.Coprime Y.label.q) :
    X.label.η a * inv (I.edgeCycle X.generator (A.atLocal d A.q₀) X.trivial) +
      Y.label.η a * inv (I.edgeCycle Y.generator (A.atLocal d A.q₁) Y.trivial) +
      (Y.label.η a - X.label.η a) = 0 := by
  obtain ⟨O,eq⟩ := data a ha hx hy
  rw [X.read I inv d hx, Y.read I inv d hy, O.sum] at eq
  exact eq

/-- The two scalar tests come with opposite signs in the order
baseline, replacement. -/
theorem signs (coprime : X.label.q.Coprime Y.label.q)
    (data : Brauer I inv d X Y p) :
    inv (I.edgeCycle X.generator (A.atLocal d A.q₀) X.trivial) = 1 ∧
    inv (I.edgeCycle Y.generator (A.atLocal d A.q₁) Y.trivial) = -1 := by
  constructor
  · obtain ⟨a,ha,hx,hy,h1,h0⟩ := X.label.crt Y.label coprime
    have h := principal I inv d X Y data ha hx hy
    rw [h1, h0, one_mul, zero_mul, add_zero, zero_sub, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
  · obtain ⟨a,ha,hy,hx,h1,h0⟩ := Y.label.crt X.label coprime.symm
    have h := principal I inv d X Y data ha hx hy
    rw [h1, h0, zero_mul, one_mul, zero_add, sub_zero] at h
    exact eq_neg_of_add_eq_zero_left h

/-- Under arithmetic Frobenius, the common scalar of equation (6) is
one. The compact-support subtraction itself supplies the other minus
sign. -/
theorem reciprocity (coprime : X.label.q.Coprime Y.label.q)
    (data : Brauer I inv d X Y p) : I.Reciprocity inv d (1 : R) := by
  obtain ⟨h₀,h₁⟩ := signs I inv d X Y coprime data
  rintro v (rfl | rfl)
  · refine ⟨X.generator,fun hχ => ?_⟩
    rw [Sites.weight, if_pos rfl]
    exact h₀
  · refine ⟨Y.generator,fun hχ => ?_⟩
    rw [Sites.weight, if_neg A.distinct.symm, if_pos rfl]
    exact h₁

end Selmer.Reciprocity

#print axioms Selmer.Reciprocity.symbol_carry
#print axioms Selmer.Reciprocity.Ordinary.unramified
#print axioms Selmer.Reciprocity.Label.crt
#print axioms Selmer.Reciprocity.Label.prod
#print axioms Selmer.Reciprocity.Outside.sum
#print axioms Selmer.Reciprocity.Mark.read
#print axioms Selmer.Reciprocity.principal
#print axioms Selmer.Reciprocity.signs
#print axioms Selmer.Reciprocity.reciprocity

