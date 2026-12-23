import MRChecks.FrobRecord
import MRChecks.Localize

/-!
# Building the localization certificate at a large history

Use the old Selmer groups and the comparison maps before a list
of classes has been chosen. The sampling input concerns the scalar
counts for bounded lists, of the specified size, on a quotient
through which just the selected rows factor.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.OldSpaces
open MRChecks.ScalarRows MRChecks.EvaluationLists MRChecks.FrobRecord
open MRChecks.Quotas MRChecks.Histories MRChecks.Prime MRChecks.Fourier Module

variable {p d : ℕ} [Fact p.Prime] {Γ B I : Type} [Group Γ] [Group B] {φ : Γ →* B}
    {S Y : Space p φ} {Ω H : Type}
    (P : Bounds) (T : Process Ω H) (U : H) (i : ℕ)
    (s : Finset Ω) (r z : ℝ)

structure CountsFor [Fintype I] (χ : I → Functional S) (q : Lists S Y d) (σ : Ω → Γ) where
  A : FrobRecord.Quotient χ q
  [fin : Fintype (RowsOf χ q A)]
  [inh : Nonempty (RowsOf χ q A)]
  [eq : DecidableEq (RowsOf χ q A)]
  J : Type
  [fj : Fintype J]
  [dj : DecidableEq J]
  n : ℕ
  [nz : NeZero n]
  K : ℝ
  a : ℝ
  c : ℝ
  t : ℝ
  counts : Counts (RowsOf χ q A) J n K a c t
  seen : Ω → RowsOf χ q A
  actual : ∀ y ∈ s, (seen y).val = A.down (σ y)
  weight : ∀ g, (∑ y ∈ s, if seen y = g then T.weight y else 0) =
    law counts.empirical counts.r g * ∑ y ∈ s, T.weight y
  small : bill K a c t < 1
  enough : Fintype.card (Option I) / (p:ℝ)^d + bill K a c t ≤ tolerance P

attribute [instance] CountsFor.fin CountsFor.inh CountsFor.eq CountsFor.fj CountsFor.dj
  CountsFor.nz

def smaller (x : Ω) : Set ℝ :=
  {a | a = 0 ∨ ∃ v ∈ T.lower U, a = T.rank v i x}

structure Source (x : Ω) where
  p : ℕ
  [prime : Fact p.Prime]
  Γ : Type
  B : Type
  [abs : Group Γ]
  [base : Group B]
  φ : Γ →* B
  primal : Space p φ
  dual : Space p φ
  I : Type
  [fi : Fintype I]
  χ : I → Functional primal
  all : complete χ
  d : ℕ
  res : Inflation.available primal d P.M (smaller T U i x)
  resDual : Inflation.Dual dual d P.M
  before : T.rank U i x = finrank (ZMod p) primal.E
  beforeDual : T.dual U i x = finrank (ZMod p) dual.E
  σ : Ω → Γ
  maps : ∀ y ∈ s, Nonempty (Comparison primal dual (σ y) r z (T.rank U (i+1) y))
  sample : ∀ q : Lists primal dual d, Nonempty (CountsFor P T s χ q σ)

attribute [instance] Source.prime Source.abs Source.base Source.fi

variable {P T U i s r z} {x : Ω}

theorem certificate (large : Histories.large P T U i x)
    (a : Source P T U i s r z x) :
    Nonempty (Localize.Certificate P T U i s r z) := by
  have h : ∀ b ∈ smaller T U i x, P.M + b ≤ finrank (ZMod a.p) a.primal.E := by
    intro b hb
    rw [← a.before]
    rcases hb with h|⟨v,hv,h⟩
    · rw [h,add_zero]; exact large.1
    · rw [h]; exact large.2.2 v hv
  have h' : P.M ≤ (finrank (ZMod a.p) a.dual.E : ℝ) := a.beforeDual ▸ large.2.1
  obtain ⟨q,ind⟩ := produce a.χ a.all a.res a.resDual h h'
  obtain ⟨m⟩ := a.sample q
  refine ⟨{
    G := RowsOf a.χ q m.A
    J := Option a.I
    I := m.J
    p := a.p
    d := a.d
    n := m.n
    A := m.K
    a := m.a
    c := m.c
    t := m.t
    e := m.counts
    f := m.seen
    F := F a.χ q m.A
    count := m.weight
    rows := rowsOf a.χ q m.A ind
    small := m.small
    enough := m.enough
    change := ?_ }⟩
  intro y hy
  exact FrobRecord.change a.χ q m.A a.all (m.actual y hy) (a.maps y hy).some

end MRChecks.OldSpaces
#print axioms MRChecks.OldSpaces.certificate
