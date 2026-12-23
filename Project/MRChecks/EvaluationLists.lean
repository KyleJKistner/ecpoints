import MRChecks.Inflation

/-!
# Selecting the localization rows before drawing the fresh prime

The primal list runs through all nonzero functionals. A single
additional row on the dual suffices. Even on a nonsplit step we may
record that row and ignore it in the dimension comparison.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.EvaluationLists
open MRChecks.ScalarRows Module LinearMap

variable {p : ℕ} [Fact p.Prime] {Γ B I : Type} [Group Γ] [Group B] {φ : Γ →* B}
    (S Y : Space p φ) (χ : I → Functional S) (d : ℕ)

structure Lists where
  primal : I → Fin d → S.E
  test : Functional Y
  dual : Fin d → Y.E

variable {S Y d} (q : Lists S Y d)

def value : Option I → Γ → Fin d → ZMod p
  | some i => rows S (χ i) (q.primal i)
  | none => rows Y q.test q.dual

theorem additive (j : Option I) {g : Γ} (hg : g ∈ φ.ker) (h : Γ) :
    value χ q j (g*h) = value χ q j g + value χ q j h := by
  cases j
  · exact ScalarRows.add Y q.test q.dual hg h
  · exact ScalarRows.add _ _ _ hg h

def complete (χ : I → Functional S) :=
  (∀ i, χ i ≠ 0) ∧ ∀ lin : Functional S, lin ≠ 0 → ∃ i, χ i = lin

theorem produce {M : ℝ} {lower : Set ℝ}
    (all : complete χ)
    (primal : Inflation.available S d M lower) (dual : Inflation.Dual Y d M)
    (high : ∀ r ∈ lower, M + r ≤ finrank (ZMod p) S.E)
    (high' : M ≤ (finrank (ZMod p) Y.E : ℝ)) :
    ∃ l : Lists S Y d, ∀ j, independent (value χ l j) φ := by
  choose f hf using fun i => Inflation.primal S d M lower high primal (all.1 i)
  obtain ⟨k,t,ht⟩ := Inflation.dual Y d M dual high'
  refine ⟨⟨f,dual.test k,t⟩,?_⟩
  intro j
  cases j with
  | some i => exact hf i
  | none => exact ht

variable (S Y)

/-- U is the quotient of the unramified space. A localized Frobenius
value is projected to that quotient. At a split place the possible
singular image V separates nonzero unramified dual values. -/
structure Comparison (σ : Γ) (r z next : ℝ) where
  E' : Type
  U : Type
  V : Type
  [e₁ : AddCommGroup E']
  [u : AddCommGroup U]
  [v₁ : AddCommGroup V]
  [me₁ : Module (ZMod p) E']
  [mu : Module (ZMod p) U]
  [mv : Module (ZMod p) V]
  [fe₁ : FiniteDimensional (ZMod p) E']
  [fv : FiniteDimensional (ZMod p) V]
  quotient : S.H →ₗ[ZMod p] U
  onto : Function.Surjective quotient
  sing : E' →ₗ[ZMod p] V
  pair : V →ₗ[ZMod p] Dual (ZMod p) Y.E
  compare : ker sing ≃ₗ[ZMod p] ker (quotient.comp (S.x σ))
  orth : ∀ a, pair (sing a) = 0
  before : r = finrank (ZMod p) S.E
  after : next = finrank (ZMod p) E'
  s : ℕ
  net : z = (finrank (ZMod p) V : ℝ) - finrank (ZMod p) U - s
  dual : s = 0 ∨ (s = 1 ∧ ∀ e, Y.x σ e ≠ 0 → ∃ a, pair a e ≠ 0)

attribute [instance] Comparison.e₁ Comparison.u Comparison.v₁ Comparison.me₁
  Comparison.mu Comparison.mv Comparison.fe₁ Comparison.fv

variable {S Y} {σ : Γ} {r z next : ℝ}

def localData (all : complete χ) (a : Comparison S Y σ r z next) :
    Rows.Change (fun j => value χ q j σ) r z next where
  E := S.E
  E' := a.E'
  U := a.U
  V := a.V
  W := Dual (ZMod p) Y.E
  loc := a.quotient.comp (S.x σ)
  sing := a.sing
  pair := a.pair
  compare := a.compare
  orth := a.orth
  before := a.before
  after := a.after
  s := a.s
  net := a.net
  primal := by
    intro f ne
    have nz : f.comp a.quotient ≠ 0 := by
      intro zero
      apply ne
      apply LinearMap.ext
      intro u
      obtain ⟨v,rfl⟩ := a.onto u
      exact congrArg (fun t : Functional S => t v) zero
    obtain ⟨j,hj⟩ := all.2 _ nz
    refine ⟨some j, fun i => ⟨q.primal j i,?_⟩⟩
    rw [value,rows,hj]
    rfl
  dual := by
    rcases a.dual with h|⟨h,pair⟩
    · exact .inl h
    refine .inr ⟨h,none,?_⟩
    intro none'
    funext i
    have vanish : Y.x σ (q.dual i) = 0 := by
      by_contra ne
      obtain ⟨v,hv⟩ := pair _ ne
      exact hv (by rw [none']; rfl)
    rw [value,rows,vanish,map_zero]
    rfl

end MRChecks.EvaluationLists
#print axioms MRChecks.EvaluationLists.produce
#print axioms MRChecks.EvaluationLists.localData
