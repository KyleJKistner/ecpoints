import Selmer.PrimeAdvanceBudget
import Selmer.PrimeAdvanceBoxes

/-!
# The uniform law off the exceptional ramification supports

The analytic input is a pair of unconditioned inequalities for actual
class counts. It is required only for the canonical one-radical images
satisfying all of the degree, quadratic and discriminant tests. It
does not include any count for deleted marks or any interval difference.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.PrimeWindow
open Fintype Selection Selection.Model Marked PrimeImage Rates
open Support (BadFields rad)
open scoped Classical

variable {U : Type} {good : ℕ → Prop}

/-- P is the currently exposed support. O is the fixed outside support. -/
structure Safe (F : BadFields U good) (Y₀ N T : ℕ) (O P : Finset ℕ) : Prop where
  outside : O.card ≤ T^2
  size : P.card ≤ 2*T^2
  nonzero : rad P ≠ 0
  height : rad P ≤ N^2
  small : ∀ v, F.bad v → rad (F.support v) ∣ rad P → F.disc v < Y₀

section Test
variable {G M A B X Y Z : Type} {p k : ℕ}
  [Fintype G] [Fintype M] [Fintype A] [Fintype B] [DecidableEq B]
  [Group G] [Group M] [NeZero p] [Fintype X] [Fintype Y] [Fintype Z]
  (L : Model G M A B p k)

local instance smallType (u : Vec B p k) : Fintype (Small L u) := PrimeImage.finite L u

/-- Each occurrence relation records containment of bad subfields in
the one-radical field. The support of a subfield can only decrease. -/
structure Fields (F : BadFields U good) (P : Finset ℕ) (B : Type) (p k : ℕ) where
  ram : Vec B p k → Finset ℕ
  disc : Vec B p k → ℕ
  below : Vec B p k → U → Prop
  bounded : ∀ u, disc u ≤ F.B * rad (ram u) ^ F.D
  known : ∀ u, ram u ⊆ P
  unramified : ∀ u v, below u v → F.bad v → F.support v ⊆ ram u

variable {F : BadFields U good} {P O : Finset ℕ} {Y₀ N T : ℕ}

/-- The estimates supplied by the prime ideal theorem for the small
Galois groups, with the arithmetic correspondence at active marks. -/
def RawEstimates (X Z : Type) [Fintype X] [Fintype Z]
    (g : Y → G) (live : Y → Prop) (fields : Fields F P B p k)
    (Y₀ N D Q : ℕ) (R : ℚ) : Prop :=
  ∀ u : Vec B p k, card (Small L u) ≤ D*Q → NoQuadratic (Small L u) →
    fields.disc u ≤ F.B * (N^2)^F.D →
    (∀ v, fields.below u v → F.bad v → F.disc v < Y₀) →
    ∃ f : X ⊕ Y ⊕ Z → Option (Small L u),
      (∀ y, live y → f (.inr (.inl y)) = some ((joint L u).rangeRestrict (g y))) ∧
      estimate f R ∧ estimate (fun x => f (.inl x)) R

/-- The readings concern outside or fixed primes. As an alternative
one may bound the actual probability of the conditioning event. -/
def Controlled (O : Finset ℕ) (T b₀ m r : ℕ) (a : Vec B p k) (W : A → Prop) : Prop :=
  (∃ S : Finset ℕ, S.card ≤ b₀ ∧ Nonempty (B ↪ ↥(O ∪ S))) ∨
    scale r T ≤ scale m T * L.den (uniform G) a W

def Law (D T l : ℕ) (ε K : ℚ) (g : Y → G) (live : Y → Prop)
    (a : Vec B p k) (W : A → Prop) : Prop :=
  K * loss l 0 T < (card (Cell L g a W) : ℚ) ∧
    (T : ℚ)^2 * (∑ x, |Discrepancy.delta L a W g live x|) < ε ∧
    ∀ E : A → Prop, (∃ s, L.condition a (fun x => W x ∧ E x) s) →
      1 / (2 * (D : ℚ)) <
        Exposure.uniform (fun y : Cell L g a W => value L g live (hit E) y.val)

end Test

/-- The conditional prime law for every valid test at one support. -/
def AtSupport (F : BadFields U good) (T m r D Q d c J b b₀ l : ℕ) (ε K : ℚ)
    (Y₀ N : ℕ) (O P : Finset ℕ) : Prop :=
    ∀ {G M A B X Y Z k₀ : Type} {p k : ℕ}
      [Fintype G] [Fintype M] [Fintype A] [Fintype B] [DecidableEq B]
      [Group G] [Group M] [NeZero p] [Fintype X] [Fintype Y] [Fintype Z] [Field k₀]
      (L : Model G M A B p k) (ρ : M →* Scalar.Plane k₀)
      (g : Y → G) (live : Y → Prop) (a : Vec B p k) (W : A → Prop)
      (H : ℚ) (fields : Fields F P B p k),
    Window X Y Z T m d c J b H P live →
    card M ≤ D → p^k ≤ Q → Function.Surjective L.r →
    Function.Surjective L.cl → Atoms.ClassLabel L.cl →
    Odd p → (p : k₀) = 0 → Scalar.Full ρ → Scalar.Special ρ →
    (∀ s, ρ s = 1 → ∃ n : ℕ, s ^ (p ^ n) = 1) →
    RawEstimates L X Z g live fields Y₀ N D Q (H / scale m T) →
    (∃ s, L.condition a W s) → Controlled L O T b₀ m r a W →
    Law L D T l ε K g live a W

/-- Uniformity comes before the model and history. A sufficiently
large T works even when the next field, class test and support are
adaptively chosen. -/
def UniformLaw (F : BadFields U good) (T m r D Q d c J b b₀ l : ℕ) (ε K : ℚ) : Prop :=
  ∀ {Y₀ N : ℕ} {O P : Finset ℕ}, Safe F Y₀ N T O P →
    AtSupport F T m r D Q d c J b b₀ l ε K Y₀ N O P

set_option maxHeartbeats 900000 in
theorem uniform_law (F : BadFields U good) {m r D Q : ℕ}
    (hm : 0 < m) (hr : 0 < r) (hD : 0 < D) (hQ : 0 < Q)
    (d c J b b₀ l : ℕ) {ε K : ℚ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, UniformLaw F T m r D Q d c J b b₀ l ε K := by
  obtain ⟨n,h₁⟩ := conditional_prime_law hm hr hD hQ (d+2) (c + excess J b) b₀ l hε hK
  obtain ⟨n',h₂⟩ := dominates hm d c 1 0 4
  refine ⟨n+n'+1,?_⟩
  intro T hT Y₀ N O P safe G M A B X Y Z k₀ p k _ _ _ _ _ _ _ _ _ _ _ _ L ρ
    g live a W H fields window deg q onto surj cl odd char full spec kernel raw feasible bound
  have large : 4 * loss d c T ≤ scale m T := by
    have hh := h₂ T (by omega) 0 (Nat.zero_le _)
    rw [pow_zero, mul_one] at hh
    have ht : 1 ≤ (T : ℚ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr (by omega))
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) ht)
      (loss_pos _ _ _).le).trans hh.le
  obtain ⟨I,hi,lo,up,down,del,inc⟩ := window.interval safe.size large
  letI : ∀ u : Vec B p k, Fintype (Small L u) := fun u => PrimeImage.finite L u
  refine h₁ T (by omega) L I H g live a W (S := fun u => Small L u)
    (fun u => probe L u onto) deg q surj cl
    ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans del) ?_ inc feasible ?_
  · intro u degree
    have support := fields.known u
    have hram : rad (fields.ram u) ≤ N^2 := by
      have hdiv : rad (fields.ram u) ∣ rad P :=
        Finset.prod_dvd_prod_of_subset _ _ (fun p => p) support
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero safe.nonzero) hdiv).trans safe.height
    have hdisc := (fields.bounded u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hram F.D))
    have small (v : U) (hv : fields.below u v) (hb : F.bad v) : F.disc v < Y₀ :=
      safe.small v hb (Finset.prod_dvd_prod_of_subset _ _ (fun p => p)
        ((fields.unramified u v hv hb).trans support))
    obtain ⟨f,agree,high,low⟩ := raw u (degree.trans (Nat.mul_le_mul_left D q))
      (no_quadratic L u ρ onto odd char full spec kernel) hdisc small
    exact endpoints _ g live f I hi lo agree (by rw [up]; exact high)
      (by rw [down]; exact low) del
  · rcases bound with ⟨S,hS,⟨e⟩⟩|h
    · have hcard := card_le_of_injective _ e.injective
      rw [Fintype.card_coe] at hcard
      exact Or.inl (hcard.trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add safe.outside hS)))
    · exact Or.inr h

end Selmer.PrimeWindow

#print axioms Selmer.PrimeWindow.uniform_law
