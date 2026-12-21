import Selmer.LineLocal
import Mathlib.LinearAlgebra.StdBasis

/-!
# Adaptive elimination of the quotient Selmer line

Condition on the retained data defining the initial relaxed space R.
The comparison hypothesis concerns all conjugacy-invariant events in
a finite quotient recording a single class. Both the quotient and the
cyclotomic level may depend on the history, position and class.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line
open Trials Module Fintype
open scoped Classical

variable {Γ k R Ω H : Type*} [Group Γ] [Field k] [AddCommGroup R] [Module k R]

/-- Linear representatives for the initial relaxed classes and the possible
cyclotomic class. Set z to zero for a nontrivial character. -/
structure Classes (A : Plane Γ k) (R : Type*) [AddCommGroup R] [Module k R] where
  rep : R →ₗ[k] (Γ → k)
  closed : ∀ r, A.Closed (rep r)
  faithful : ∀ r, A.Principal (rep r) → r = 0
  z : R
  trivial : z ≠ 0 → ∀ g, A.m g = 1

variable {A : Plane Γ k} (X : Classes A R)

namespace Classes
def line : Submodule k R := Submodule.span k {X.z}

theorem protected_mem {r : R} (h : A.Protected (X.rep X.z) (X.rep r)) : r ∈ X.line := by
  rcases h with h|⟨_,t,e⟩
  · rw [X.faithful r h]
    exact Submodule.zero_mem _
  have eq : r = t • X.z := by
    apply sub_eq_zero.mp
    apply X.faithful
    refine ⟨0,fun g => ?_⟩
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,e,sub_self,mul_zero,sub_zero]
  exact Submodule.mem_span_singleton.mpr ⟨t,eq.symm⟩

end Classes

/-- The exact histories need only determine the past Frobenius lifts
and support tests through the one due immediately before the next draw. -/
structure Process (Ω H Γ : Type*) where
  seen : ℕ → Ω → H
  ok : ℕ → Ω → Prop
  fr : ℕ → Ω → Γ

variable (B : Process Ω H Γ)

namespace Process

def Adapted (m : ℕ) : Prop :=
  ∀ i < m, ∀ a b, B.seen i a = B.seen i b →
    (∀ j ≤ i, B.ok j a → B.ok j b) ∧ ∀ j < i, B.fr j a = B.fr j b

def good (m : ℕ) (a : Ω) := ∀ i < m, B.ok i a

def stays (x : Γ → k) (m : ℕ) (a : Ω) := ∀ i < m, B.ok i a ∧ x (B.fr i a) = 0

variable [Fintype Ω] (μ : Law Ω)

/-- A finite field of definition and a conditional prime comparison.
The mass multiplier is that of the entire fibre, including all futures.
The variable z can be recorded at level two even for a level-one test. -/
def Compared (A : Plane Γ k) (z x : Γ → k) (ε : ℚ) (i : ℕ) (a : Ω) : Prop :=
  ∃ (G C : Type) (_ : Group G) (_ : CommGroup C) (_ : Fintype G)
    (P : Plane G k) (π : Γ →* G) (η : G →* C) (y w : G → k),
    Function.Surjective π ∧
    (∀ g, P.l (π g) = A.l g) ∧ (∀ g, P.m (π g) = A.m g) ∧
    (∀ g, P.b (π g) = A.b g) ∧ (∀ g, y (π g) = x g) ∧ (∀ g, w (π g) = z g) ∧
    P.Determinant η ∧ P.Cyclotomic η w ∧
    (∀ b, B.seen i b = B.seen i a → P.Width η (π (B.fr i b))) ∧
    ∀ T : G → Prop, (∀ g, P.Width η g → ∀ s : G, T (s*g*s⁻¹) ↔ T g) →
      μ.mass (fun b => B.seen i b = B.seen i a ∧ T (π (B.fr i b))) ≤
        ((card {g : P.Samples η // T g.val} : ℚ) / card (P.Samples η) + ε) *
          μ.mass (fun b => B.seen i b = B.seen i a)

variable [Fintype k]

theorem single (ns : A.Nonsplit) (distinct : ∃ c, A.l c ≠ A.m c)
    (prime : PrimeField k) {z x : Γ → k} (hx : A.Closed x) (out : ¬ A.Protected z x)
    {ε : ℚ} {i : ℕ} {a : Ω} (h : B.Compared μ A z x ε i a) :
    μ.mass (fun b => B.seen i b = B.seen i a ∧ x (B.fr i b) = 0) ≤
      (1 / (card k : ℚ) + ε) * μ.mass (fun b => B.seen i b = B.seen i a) := by
  obtain ⟨G,C,gr,cg,fg,P,π,η,y,w,sur,l,m,d,eval,cy,det,cycl,_,compare⟩ := h
  have nc : P.Nonsplit := by
    rintro ⟨t,ht⟩
    exact ns ⟨t,fun g => by rw [← d,ht,l,m]⟩
  obtain ⟨c,hc⟩ := distinct
  have dc : ∃ c, P.l c ≠ P.m c := ⟨π c, by rwa [l,m]⟩
  have closed : P.Closed y := by
    intro g h
    obtain ⟨u,rfl⟩ := sur g
    obtain ⟨v,rfl⟩ := sur h
    rw [← map_mul,eval,eval,eval,m,hx]
  have outside : ¬ P.Protected w y := by
    rintro (⟨t,ht⟩|⟨tr,t,ht⟩)
    · exact out (.inl ⟨t,fun g => by rw [← eval,ht,m]⟩)
    · exact out (.inr ⟨fun g => by rw [← m,tr],t,fun g => by rw [← eval,ht,cy]⟩)
  have hprob := P.probability η nc dc prime det cycl closed outside
  have step := compare (fun g => y g = 0) (fun _ hg => P.zero_conj η closed hg)
  simp only [eval] at step
  exact step.trans (mul_le_mul_of_nonneg_right (add_le_add_right hprob _) (μ.mass_nonneg _))

variable [Fintype H]

/-- Every comparison is made before the next draw and only for classes
still alive. No conditional independence of the primes is used. -/
theorem survive (ns : A.Nonsplit) (distinct : ∃ c, A.l c ≠ A.m c)
    (prime : PrimeField k) {z x : Γ → k} (hx : A.Closed x) (out : ¬ A.Protected z x)
    {ε : ℚ} (pos : 0 ≤ ε) {m : ℕ} (adapt : B.Adapted m)
    (step : ∀ i < m, ∀ a, B.stays x i a → B.ok i a → B.Compared μ A z x ε i a) :
    μ.mass (B.stays x m) ≤ (1 / (card k : ℚ) + ε)^m := by
  let q := 1 / (card k : ℚ) + ε
  have nn : 0 ≤ q := add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) pos
  suffices ∀ j ≤ m, μ.mass (B.stays x j) ≤ q^j from this m le_rfl
  intro j hj
  induction j with
  | zero => rw [pow_zero]; exact μ.mass_le_one _
  | succ i ih =>
    have hi : i < m := hj
    let active (a : Ω) := B.stays x i a ∧ B.ok i a
    rw [pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hi.le) nn)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (μ.mono (A := active) (fun _ h => h.1)) nn)
    have f : 1 - (1-q) = q := by ring
    conv_rhs => lhs; rw [← f]
    refine μ.contract (B.seen i) active _ (fun b => ¬ x (B.fr i b) = 0)
      (sub_le_self _ nn) (fun b hb => not_not.mpr (hb i (Nat.lt_succ_self i)).2) ?_ ?_
    · intro a b ha e
      obtain ⟨ok,fr⟩ := adapt i hi a b e
      refine ⟨fun j hj => ?_, ok i le_rfl (ha i (Nat.lt_succ_self i)).1⟩
      have prev := ha j (Nat.lt_succ_of_lt hj)
      exact ⟨ok j hj.le prev.1,by rw [← fr j hj,prev.2]⟩
    · intro a ha
      have h := B.single μ ns distinct prime hx out (step i hi a ha.1 ha.2)
      rw [μ.complement (fun b => B.seen i b = B.seen i a) (fun b => x (B.fr i b) = 0)]
      dsimp only [q]
      linarith only [h]


/-- This event sees only the tested primes. In particular it forgets the
support decisions, the designated prime and the conditions at pN. -/
def escaped (m : ℕ) (f : Fin m → Γ) : Prop :=
  ∃ r : R, r ∉ X.line ∧ ∀ i, X.rep r (f i) = 0

def read (m : ℕ) (a : Ω) (i : Fin m) := B.fr i.val a

/-- Sampling is needed only for each individual surviving class. -/
def Estimates (m : ℕ) (ε : ℚ) : Prop :=
  ∀ r, r ∉ X.line → ∀ i < m, ∀ a, B.stays (X.rep r) i a → B.ok i a →
    B.Compared μ A (X.rep X.z) (X.rep r) ε i a

variable [FiniteDimensional k R]

theorem eliminate (ns : A.Nonsplit) (distinct : ∃ c, A.l c ≠ A.m c)
    (prime : PrimeField k) {ε : ℚ} (pos : 0 ≤ ε) {m : ℕ} (adapt : B.Adapted m)
    (step : B.Estimates X μ m ε) :
    μ.mass (fun a => escaped X m (B.read m a)) ≤
      μ.mass (fun a => ¬ B.good m a) + (card k : ℚ)^(finrank k R) * (1 / (card k : ℚ) + ε)^m := by
  letI : Fintype R := Fintype.ofEquiv _ (Module.finBasis k R).equivFun.symm.toEquiv
  let E (r : R) (a : Ω) := r ∉ X.line ∧ B.stays (X.rep r) m a
  have each (r : R) : μ.mass (E r) ≤ (1 / (card k : ℚ) + ε)^m := by
    by_cases h : r ∈ X.line
    · have zero : μ.mass (E r) = 0 := by simp [Law.mass,E,h]
      rw [zero]
      exact pow_nonneg (add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) pos) _
    exact (μ.mono (B := B.stays (X.rep r) m) (fun _ ha => ha.2)).trans
      (B.survive μ ns distinct prime (X.closed r) (fun e => h (X.protected_mem e))
        pos adapt (step r h))
  refine le_trans (μ.union (B := fun a => ¬ B.good m a) (C := fun a => ∃ r, E r a) ?_)
    (add_le_add le_rfl ?_)
  · rintro a ⟨r,hr,zero⟩
    by_cases good : B.good m a
    · exact Or.inr ⟨r,hr,fun i hi => ⟨good i hi, zero ⟨i,hi⟩⟩⟩
    · exact Or.inl good
  · refine (μ.cover Finset.univ E (fun _ h => by
      obtain ⟨r,hr⟩ := h
      exact ⟨r,Finset.mem_univ _,hr⟩)).trans ?_
    refine le_trans (Finset.sum_le_sum (fun r _ => each r)) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Module.card_fintype (Module.finBasis k R), Fintype.card_fin, Nat.cast_pow]

end Process

namespace Classes
variable {I : Type*} [Fintype I] [FiniteDimensional k R]

/-- Inertia coordinates at the relaxed width-two primes. -/
def inertia (τ : I → Γ) : R →ₗ[k] (I → k) where
  toFun r i := X.rep r (τ i)
  map_add' r s := by funext i; simp
  map_smul' c r := by funext i; simp

theorem initial_bound (τ : I → Γ) (fixed : Submodule k R)
    (unram : ∀ r, (∀ i, X.rep r (τ i) = 0) → r ∈ fixed) :
    finrank k R ≤ finrank k fixed + card I := by
  let L := X.inertia τ
  have inc : LinearMap.ker L ≤ fixed := by
    intro r hr
    exact unram r (fun i => congrFun (LinearMap.mem_ker.mp hr) i)
  have h := (LinearMap.range L).finrank_le
  rw [Module.finrank_pi] at h
  rw [← L.finrank_range_add_finrank_ker, Nat.add_comm]
  exact Nat.add_le_add (Submodule.finrank_mono inc) h

end Classes
end Selmer.Line

#print axioms Selmer.Line.Classes.protected_mem
#print axioms Selmer.Line.Process.single
#print axioms Selmer.Line.Process.survive
#print axioms Selmer.Line.Process.eliminate
#print axioms Selmer.Line.Classes.initial_bound
