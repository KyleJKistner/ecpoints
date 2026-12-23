import MRField.Release.Selmer.Reciprocity

/-!
# The global sum from scalar compact support

Adding places to the auxiliary scalar trace is permitted. A single
fixed S will generally not contain the divisors of the CRT integers.
We compare the two traces on local cycles at each mark, with no
compatibility assumption on the rest of their cochain domains.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Auxiliary

open Boundary Inflation Reciprocity

variable {R Γ S : Type*} [CommRing R] [Group Γ] [DecidableEq S]
  {A : Sites Γ S} {χ : Γ →* R} {v : S}
  {G T : Type*} [Group G] [DecidableEq T]
  {B : Sites G T} {τ : G →* R} {ψ : Direction G R} {κ : G → R}

omit [DecidableEq T] in
theorem closed (k : ∀ g h, κ (g*h) = κ g + τ g * κ h) (ψ : Direction G R) :
    d₂ τ (edge ψ τ κ) = 0 := by
  funext g h i
  simp only [d₂, edge, ψ.add, k, map_mul, Pi.zero_apply]
  ring

/-- Global reciprocity for a scalar symbol from the boundary rule alone. -/
theorem sum_zero [Fintype T] (tr : B.Top R →ₗ[R] R)
    (kill : ∀ a, tr (B.compact τ a) = 0)
    (k : ∀ g h, κ (g*h) = κ g + τ g * κ h) (ψ : Direction G R) :
    ∑ v, tr (B.atPlace v (B.restrict₂ (edge ψ τ κ) v)) = 0 := by
  have h := kill (edge ψ τ κ)
  rw [Sites.compact, closed k, B.decompose, map_sum] at h
  exact h

variable {d : Direction Γ R} {tr : A.Top R →ₗ[R] R} {z : B.Top R →ₗ[R] R} {a : ℕ}

/-- Restriction and compatibility on *all* local scalar cocycles, for one
old mark. The other local group is allowed to be a refinement. -/
structure Match (X : Mark A χ v) (d : Direction Γ R) (tr : A.Top R →ₗ[R] R)
    (a : ℕ) (τ : G →* R) (ψ : Direction G R) (κ : G → R)
    (z : B.Top R →ₗ[R] R) (i : T) where
  π : B.D i →* A.D v
  action : ∀ g, τ (B.loc i g) = χ (A.loc v (π g))
  direction : ∀ g, ψ.ψ (B.loc i g) = d.ψ (A.loc v (π g))
  kummer : ∀ g, κ (B.loc i g) = X.κ a (π g)
  agree : ∀ b, d₂ (χ.comp (A.loc v)) b = 0 →
    z (B.atPlace i (fun g h => b (π g) (π h))) = tr (A.atPlace v b)

variable {X : Mark A χ v} {i : T}

theorem Match.read (J : Match X d tr a τ ψ κ z i) (ha : a.Coprime X.label.q) :
    z (B.atPlace i (B.restrict₂ (edge ψ τ κ) i)) = tr (0,X.localCup d a) := by
  let b := edge (A.atLocal d v) (χ.comp (A.loc v)) (X.κ a)
  have hb : d₂ (χ.comp (A.loc v)) b = 0 := by
    funext g h l
    simp only [b,d₂,edge,X.multiple ha,X.generator.add,MonoidHom.comp_apply,
      X.trivial, Direction.add, Pi.zero_apply]
    ring
  have he : B.restrict₂ (edge ψ τ κ) i = fun g h => b (J.π g) (J.π h) := by
    funext g h
    simp only [b, Sites.restrict₂, edge, J.action, J.direction, J.kummer,
      MonoidHom.comp_apply, Sites.atLocal]
  rw [he]
  exact J.agree b hb

/-- Index the two marks by none and some none, the remaining places
by the finite set O.s. It may include primes of valuation zero. -/
structure Cover (X : Mark A χ A.q₀) (Y : Mark A χ A.q₁)
    (d : Direction Γ R) (tr : A.Top R →ₗ[R] R)
    {p a : ℕ} (O : Outside p X.label Y.label a) where
  G : Type
  [group : Group G]
  B : Sites G (Option (Option ↥O.s))
  τ : G →* R
  ψ : Direction G R
  κ : G → R
  cocycle : ∀ g h, κ (g*h) = κ g + τ g * κ h
  z : B.Top R →ₗ[R] R
  kill : ∀ b, z (B.compact τ b) = 0
  left : Match X d tr a τ ψ κ z none
  right : Match Y d tr a τ ψ κ z (some none)
  outside : ∀ r : O.s, z (B.atPlace (some (some r))
    (B.restrict₂ (edge ψ τ κ) (some (some r)))) = O.cost r

attribute [instance] Cover.group

variable {p : ℕ} {X₀ : Mark A χ A.q₀} {X₁ : Mark A χ A.q₁}

theorem Cover.sum {O : Outside p X₀.label X₁.label a}
    (C : Cover X₀ X₁ d tr O) (h₀ : a.Coprime X₀.label.q) (h₁ : a.Coprime X₁.label.q) :
    tr (0,X₀.localCup d a) + tr (0,X₁.localCup d a) + (∑ r ∈ O.s, O.cost r) = 0 := by
  have h := sum_zero C.z C.kill C.cocycle C.ψ
  rw [Fintype.sum_option, Fintype.sum_option, C.left.read h₀, C.right.read h₁] at h
  simp only [C.outside] at h
  rw [add_assoc, Finset.sum_subtype O.s (fun _ => Iff.rfl)]
  exact h

variable {G₂ G₃ G₄ U₁ U₂ A₁ A₂ L₃ : Type*}
  [AddCommGroup G₂] [Module R G₂] [AddCommGroup G₃] [Module R G₃]
  [AddCommGroup G₄] [Module R G₄] [AddCommGroup U₁] [Module R U₁]
  [AddCommGroup U₂] [Module R U₂] [AddCommGroup A₁] [Module R A₁]
  [AddCommGroup A₂] [Module R A₂] [AddCommGroup L₃] [Module R L₃]
  {Q : Trace.Scalar R G₂ G₃ G₄ U₁ U₂ A₁ A₂ L₃}
  {inv : LinearMap.ker Q.dL →ₗ[R] R}
  (I : Maps A χ Q)
  (loc : ∀ (z : A.Local R) (hz : ∀ l, d₂ (χ.comp (A.loc l)) (z l) = 0),
    tr (0,z) = inv ⟨I.local₂ z, I.closed z hz⟩)

include loc in
theorem mark_value (X : Mark A χ v) (d : Direction Γ R) (ha : a.Coprime X.label.q) :
    tr (0,X.localCup d a) = inv (X.cycle I d ha) := by
  have hb (l : S) : d₂ (χ.comp (A.loc l)) (X.localCup d a l) = 0 := by
    by_cases e : l = v
    · subst l
      rw [Mark.localCup, Pi.single_eq_same]
      funext g h s
      simp only [d₂, edge, X.add ha, MonoidHom.comp_apply, X.trivial,
        Direction.add, Pi.zero_apply]
      ring
    · funext g h s
      simp [Mark.localCup, e, d₂]
  exact loc _ hb

/-- A family of auxiliary scalar complexes. It has no sum condition
and no assigned invariant at either ramified place. -/
def Traces (X₀ : Mark A χ A.q₀) (X₁ : Mark A χ A.q₁)
    (d : Direction Γ R) (tr : A.Top R →ₗ[R] R) (p : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → a.Coprime X₀.label.q → a.Coprime X₁.label.q →
    ∃ O : Outside p X₀.label X₁.label a, Nonempty (Cover X₀ X₁ d tr O)

include loc in
theorem brauer (h : Traces X₀ X₁ d tr p) :
    Brauer I inv d X₀ X₁ p := by
  intro a ha h₀ h₁
  obtain ⟨O,⟨C⟩⟩ := h a ha h₀ h₁
  refine ⟨O, ?_⟩
  rw [← mark_value I loc X₀ d h₀, ← mark_value I loc X₁ d h₁]
  exact C.sum h₀ h₁


/-- The direct formulation uses just the given trace. No second trace
on an old scalar model is needed. -/
def value (X : Mark A χ v) (d : Direction Γ R) (tr : A.Top R →ₗ[R] R) : R :=
  tr (0, X.generator.supported (A.atLocal d v) χ)

theorem factor (X : Mark A χ v) (ha : a.Coprime X.label.q) :
    tr (0,X.localCup d a) = X.label.η a * value X d tr := by
  rw [X.factor d ha, value, ← smul_eq_mul, ← map_smul]
  simp

theorem principal (data : Traces X₀ X₁ d tr p)
    (ha : 0 < a) (hx : a.Coprime X₀.label.q) (hy : a.Coprime X₁.label.q) :
    X₀.label.η a * value X₀ d tr + X₁.label.η a * value X₁ d tr +
      (X₁.label.η a - X₀.label.η a) = 0 := by
  obtain ⟨O,⟨C⟩⟩ := data a ha hx hy
  have e := C.sum hx hy
  rw [factor X₀ hx, factor X₁ hy, O.sum] at e
  exact e

theorem signs (coprime : X₀.label.q.Coprime X₁.label.q) (data : Traces X₀ X₁ d tr p) :
    value X₀ d tr = 1 ∧ value X₁ d tr = -1 := by
  constructor
  · obtain ⟨a,ha,hx,hy,h1,h0⟩ := X₀.label.crt X₁.label coprime
    have h := principal data ha hx hy
    rw [h1, h0, one_mul, zero_mul, add_zero, zero_sub, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
  · obtain ⟨a,ha,hy,hx,h1,h0⟩ := X₁.label.crt X₀.label coprime.symm
    have h := principal data ha hx hy
    rw [h1, h0, zero_mul, one_mul, zero_add, sub_zero] at h
    exact eq_neg_of_add_eq_zero_left h

theorem marks (coprime : X₀.label.q.Coprime X₁.label.q) (data : Traces X₀ X₁ d tr p)
    (l : S) (h : l = A.q₀ ∨ l = A.q₁) :
    ∃ Y : Generator A R l, tr (0,Y.supported (A.atLocal d l) χ) = A.weight 1 l := by
  obtain ⟨h₀,h₁⟩ := signs coprime data
  rcases h with rfl | rfl
  · refine ⟨X₀.generator, ?_⟩
    rw [Sites.weight, if_pos rfl]
    exact h₀
  · refine ⟨X₁.generator, ?_⟩
    rw [Sites.weight, if_neg A.distinct.symm, if_pos rfl]
    exact h₁

end Selmer.Auxiliary

#print axioms Selmer.Auxiliary.closed
#print axioms Selmer.Auxiliary.sum_zero
#print axioms Selmer.Auxiliary.Match.read
#print axioms Selmer.Auxiliary.brauer
#print axioms Selmer.Auxiliary.marks
