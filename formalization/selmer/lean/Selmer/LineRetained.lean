import Selmer.LinePlaces

/-!
# The correction as a function of the retained fixed-place profile

The effective width-one count is computed from a finite set of primes,
the effectiveness marks, and the triangular action on their Frobenius
lifts. The tested primes must embed in this set. Only the event that a
class outside the cyclotomic line escapes the tests is transferred.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line
open Module Fintype Filter Primitive Trials
open scoped Classical

variable {Γ : Type} {k R Ω Ω' H I S Λ : Type*} [Group Γ] [Field k]
  [AddCommGroup R] [Module k R] {A : Plane Γ k} {X : Classes A R} {N : Γ → Filter Γ}

/-- The profile determines the fixed local invariant and condition ranks,
and the classes satisfying the fixed quotient-line conditions. -/
structure LocalProfile (k R Λ : Type*) [Field k] [AddCommGroup R] [Module k R] where
  inv : Λ → ℕ
  cond : Λ → ℕ
  fixed : Λ → Submodule k R
  bound : ℕ
  uniform : ∀ l, |(cond l : ℤ) - inv l| ≤ (bound : ℤ)

namespace LocalProfile
variable (C : LocalProfile k R Λ) (X : Classes A R) (high : Prop)

def shift (l : Λ) : ℤ :=
  ((C.cond l : ℤ) - C.inv l - 2 * h0 A.m) +
    2 * (if (∀ g, A.m g = 1) ∧ high ∧ X.z ∈ C.fixed l then 1 else 0)

/-- The term with coefficient two can only cancel the global invariant
contribution. This gives a bound of two beyond the local excess. -/
theorem shift_bound (l : Λ) : |C.shift X high l| ≤ (C.bound : ℤ) + 2 := by
  have e := abs_le.mp (C.uniform l)
  rw [abs_le]
  unfold shift h0
  split <;> split <;> omega

end LocalProfile

/-- Each member of the original family has its own good-prime set,
Frobenius lifts and effectiveness marks. A test always reads an actual
effective prime of this same set. -/
structure PrimeTable (Ω' Γ : Type*) (m : ℕ) where
  primes : Ω' → Finset ℕ
  prime : ∀ a, ∀ q ∈ primes a, 2 ≤ q ∧ ∀ d : ℕ, d ∣ q → d = 1 ∨ d = q
  fr : ∀ a, ↥(primes a) → Γ
  effective : ∀ a, ↥(primes a) → Prop
  select : ∀ a, Fin m ↪ ↥(primes a)
  active : ∀ a t, effective a (select a t)

namespace PrimeTable
variable {m : ℕ} (W : PrimeTable Ω' Γ m)

def read (a : Ω') (t : Fin m) : Γ := W.fr a (W.select a t)

def flag (A : Plane Γ k) (a : Ω') (q : ↥(W.primes a)) : Bool :=
  decide (W.effective a q ∧ A.l (W.fr a q) = 1 ∧ A.m (W.fr a q) = 1 ∧ A.b (W.fr a q) ≠ 0)

def count (A : Plane Γ k) (a : Ω') : ℕ :=
  card {q : ↥(W.primes a) // W.flag A a q = true}

theorem count_eq (A : Plane Γ k) (a : Ω') :
    W.count A a = ∑ q, if W.flag A a q then 1 else 0 := by
  rw [count,Fintype.card_subtype,Finset.card_filter]

theorem tested {Q : Submodule k R} {a : Ω'}
    (tests : ∀ t, Test X Q (W.read a t)) : m ≤ W.count A a := by
  have ok (t : Fin m) : W.flag A a (W.select a t) = true := by
    obtain ⟨D,grp,s,loc,_⟩ := tests t
    apply decide_eq_true
    refine ⟨W.active a t,?_⟩
    change A.l (W.read a t) = 1 ∧ A.m (W.read a t) = 1 ∧ A.b (W.read a t) ≠ 0
    rw [← loc]
    exact ⟨s.upper,s.lower,s.shear⟩
  conv_lhs => rw [← Fintype.card_fin m]
  exact Fintype.card_le_of_injective
    (fun t : Fin m => (⟨W.select a t,ok t⟩ : {q // W.flag A a q = true}))
    (fun _ _ h => (W.select a).injective (congrArg Subtype.val h))

end PrimeTable

variable {L V U Z T : Type*}
  [AddCommGroup L] [Module k L] [AddCommGroup V] [Module k V]
  [AddCommGroup U] [Module k U] [AddCommGroup Z] [Module k Z]
  [AddCommGroup T] [Module k T] {i : L →ₗ[k] V} {j : V →ₗ[k] R}

open Bar Boundary FibreSubgroup GlobalTorsion Duality in
/-- Descent data for a member of the original family. The integer d is
specified by the cardinality of the torsion in the infinite Selmer group. -/
def DescentModel [Fintype k] (A : Plane Γ k) (N : Γ → Filter Γ)
    (D : Diagram i j U Z T) (d : ℕ) : Prop :=
  ∃ (O M I : Type) (_ : CommRing O) (_ : AddCommGroup M) (_ : Module O M)
    (f : O →+* k) (r : O) (J : Γ →* Module.End k (k × k)) (H : Γ →* Module.End O M)
    (sites : Sites Γ I) (loc : ∀ v, sites.D v → Filter (sites.D v))
    (Y : Sequence f r J H) (F : ContinuousFibre.Diagram sites J N loc)
    (Q : ∀ v, Submodule O (H1 (H.comp (sites.loc v)) (loc v))),
    Y.Preimage F Q ∧ Orbits H N ∧ Finite (Descent.fixed H) ∧ (∀ g v, J g v = A.act g v) ∧
    Nat.card (Torsion (Infinite F H Q) r) = card k ^ d ∧ Nonempty (D.SV ≃ₗ[k] (Sel F))

theorem DescentModel.rank [Fintype k] [FiniteDimensional k V]
    {D : Diagram i j U Z T} {d : ℕ} (M : DescentModel A N D d) (ns : A.Nonsplit) :
    d + h0 A.l = finrank k D.SV := by
  obtain ⟨O,M',I,rg,ag,md,f,r,J,H,sites,loc,Y,F,Q,pre,orb,fin,action,tor,⟨same⟩⟩ := M
  letI := same.finiteDimensional
  rw [same.finrank_eq]
  exact Descent.dimension Y F Q pre orb A action ns tor


namespace Process
variable (X : Classes A R) [Fintype k] [FiniteDimensional k R] [Fintype Ω] [Fintype Ω'] [Fintype H]
  (B : Process Ω H Γ) (μ : Law Ω) (ν : Law Ω') {m : ℕ} (f : Ω' → Fin m → Γ) [Fintype I]

/-- In the original experiment the local restrictions hold, even on histories
that would fail auxiliary support checks. The one comparison is unconditional. -/
theorem actual_escape (ns : A.Nonsplit) (distinct : ∃ c, A.l c ≠ A.m c)
    (prime : PrimeField k) {ε : ℚ} (pos : 0 ≤ ε) (adapt : B.Adapted m)
    (step : B.Estimates X μ m ε) {δ : ℚ} (transfer :
      ν.mass (fun a => escaped X m (f a)) ≤
        μ.mass (fun a => escaped X m (B.read m a)) + δ)
    (τ : I → Γ) (base : Submodule k R)
    (unram : ∀ r, (∀ i, X.rep r (τ i) = 0) → r ∈ base)
    (Q : Ω' → Submodule k R) (tests : ∀ a i, Test X (Q a) (f a i)) :
    ν.mass (fun a => ¬ Q a ≤ X.line) ≤
      μ.mass (fun a => ¬ B.good m a) +
        (card k : ℚ)^(finrank k base + card I) * (1 / (card k : ℚ) + ε)^m + δ := by
  have e := B.eliminate X μ ns distinct prime pos adapt step
  have le : ν.mass (fun a => ¬ Q a ≤ X.line) ≤ ν.mass (fun a => escaped X m (f a)) := by
    apply ν.mono
    intro a bad
    by_contra no
    exact bad (fun r hr => by
      by_contra outside
      exact no ⟨r,outside,fun i => Test.zero X (tests a i) hr⟩)
  refine le.trans (transfer.trans ?_)
  apply add_le_add_right
  refine e.trans ?_
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ card k from card_pos))
      (X.initial_bound τ base unram))
    (pow_nonneg (add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) pos) _)

end Process

variable [Fintype k] {m : ℕ}

/-- The raw local and global inputs. Both fixed ranks are read from the
same profile as the fixed quotient-line conditions used below. -/
def LocallyComputed (A : Plane Γ k) (N : Γ → Filter Γ)
    (C : LocalProfile k R Λ) (W : PrimeTable Ω' Γ m) (a : Ω') (l : Λ)
    (D : Diagram i j U Z T) (d : ℕ) : Prop :=
  DescentModel A N D d ∧
    ∃ h ranks : ↥(W.primes a) → ℕ,
      (∀ q, Good k (W.flag A a q) (h q) (ranks q)) ∧
      finrank k L + h0 A.m + (C.inv l + ∑ q, h q) =
        finrank k U + h0 A.l + finrank k (LinearMap.ker D.m) ∧
      finrank k D.IL = C.cond l + ∑ q, ranks q

theorem LocallyComputed.euler [FiniteDimensional k V]
    {C : LocalProfile k R Λ} {W : PrimeTable Ω' Γ m} {a : Ω'} {l : Λ}
    {D : Diagram i j U Z T} {d : ℕ}
    (h : LocallyComputed A N C W a l D d) (ns : A.Nonsplit) :
    D.Euler A (W.count A a) d ((C.cond l : ℤ) - C.inv l) := by
  obtain ⟨des,hv,ranks,good,ord,sum⟩ := h
  rw [W.count_eq]
  exact D.euler_of_places A (W.flag A a) hv ranks good (C.inv l) (C.cond l)
    d ord sum (des.rank ns)

variable [Fintype Ω] [Fintype Ω'] (B : Process Ω H Γ) (μ : Law Ω) (ν : Law Ω')
  [FiniteDimensional k U] [FiniteDimensional k T] [FiniteDimensional k L]
  [FiniteDimensional k V] [FiniteDimensional k R] [Fintype H] [Fintype I]

/-- The correction is a uniformly bounded function on the fixed profile
space. The count dominates the sample size pointwise. Its lower bound on
the dimension holds even in the discarded part of the family. -/
theorem retained_bound (Y : Global X N i j) (D : Ω' → Diagram i j U Z T)
    (P : Places S Γ N) (ns : A.Nonsplit) (distinct : ∃ c, A.l c ≠ A.m c)
    (prime : PrimeField k) (odd : (2 : k) ≠ 0)
    (pt : ∀ a, (D a).PT)
    (inj : (∀ g, A.m g = 1) → InjectiveH₂ P A.l)
    (localLift : ∀ a, ∀ x ∈ (D a).SM, Liftable A P (X.rep x))
    (C : LocalProfile k R Λ) (retain : Ω' → Λ) (W : PrimeTable Ω' Γ m) (d : Ω' → ℕ)
    (raw : ∀ a, LocallyComputed A N C W a (retain a) (D a) (d a))
    (high : Prop) (cycl : (∀ g, A.m g = 1) → X.z ≠ 0)
    (lost : Ω' → Prop)
    (profile : ∀ a, ¬ lost a → Nonempty (Profile X (D a).SM (C.fixed (retain a)) high))
    (tests : ∀ a t, Test X (D a).SM (W.read a t))
    (τ : I → Γ) (base : Submodule k R)
    (unram : ∀ x, (∀ i, X.rep x (τ i) = 0) → x ∈ base)
    {r : ℕ} (gap : finrank k base + card I + r ≤ m)
    {ε δ : ℚ} (pos : 0 ≤ ε) (small : (m : ℚ) * ((card k : ℚ)*ε) ≤ 1/2)
    (adapt : B.Adapted m) (step : B.Estimates X μ m ε)
    (transfer : ν.mass (fun a => Process.escaped X m (W.read a)) ≤
      μ.mass (fun a => Process.escaped X m (B.read m a)) + δ) :
    (∀ l, |C.shift X high l| ≤ (C.bound : ℤ) + 2) ∧
    (∀ a, m ≤ W.count A a ∧ W.count A a ≤ d a + C.bound + 2) ∧
    ν.mass (fun a => (d a : ℤ) ≠ (W.count A a : ℤ) + C.shift X high (retain a)) ≤
      ν.mass lost + (μ.mass (fun a => ¬ B.good m a) + 2 / (card k : ℚ)^r + δ) := by
  refine ⟨C.shift_bound X high,?_,?_⟩
  · intro a
    refine ⟨W.tested (tests a),?_⟩
    have h := (D a).lower Y ns (pt a) ((raw a).euler ns)
    have f := abs_le.mp (C.uniform (retain a))
    have b : h0 A.m ≤ 1 := by unfold h0; split <;> omega
    omega
  have elim := B.actual_escape X μ ν W.read ns distinct prime pos adapt step
    transfer τ base unram (fun a => (D a).SM) tests
  refine le_trans (ν.union (B := lost) (C := fun a => ¬ (D a).SM ≤ X.line) ?_)
    (add_le_add_left (elim.trans ?_) _)
  · intro a fail
    by_cases h : lost a
    · exact Or.inl h
    right
    intro inside
    obtain ⟨pr⟩ := profile a h
    have eq := (D a).corrected Y P ns (pt a) odd inj (localLift a) inside ((raw a).euler ns)
    apply fail
    unfold LocalProfile.shift
    simpa only [Profile.criterion X pr cycl,add_assoc] using eq
  · apply add_le_add_right
    apply add_le_add_left
    exact surplus (by exact_mod_cast (show 1 ≤ card k from card_pos)) pos small gap

end Selmer.Line

#print axioms Selmer.Line.DescentModel.rank
#print axioms Selmer.Line.LocalProfile.shift_bound
#print axioms Selmer.Line.PrimeTable.tested

#print axioms Selmer.Line.Process.actual_escape
#print axioms Selmer.Line.LocallyComputed.euler
#print axioms Selmer.Line.retained_bound
