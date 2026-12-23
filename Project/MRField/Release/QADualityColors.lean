import MRField.Release.QADualityPointPair

/-!
# Selecting constituents before the interpolation step

The label is a function of the character alone. The color of the
selected normalized point pair is recorded in the two full trace
palettes. A single favorable vertex and constancy recover the same
label and the two projected colors on any specified set of vertices.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 7800
namespace QADuality
open MRField Orbit SAV QAInterp MRChecks.Power MRScout.Lattice
open scoped Classical
variable {k : Type} [Field k] (A : SAV.AbVar k) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => GK k
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Change.fibre A p a k
local notation "X" => Tors A p a k
local notation "D" => Change.D A p a k
local notation "E" => param A p a k
local notation "R" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ρ" => QAInterp.rep (pointAction A k) p a
local notation "γ" => untwisted (pointAction A k) p a
open AlgebraicGeometry OAI.NumberTheory.Transcendence MRScout.Abelian
variable {A} [Algebra k ℂ] {L : (group A).alg.X.Line}
    {T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L}
    {j : AlgebraicClosure k →ₐ[k] ℂ}
local notation "Q" => Fraction.RatRing p (AddMonoid.End (Tors A p a k))
namespace Choice
variable {I : Type} {x : I → Fraction.RatRing p (AddMonoid.End (Tors A p a k))}
   (P : ∀ i, Projection A T j (x i)) {m l M d n : ℕ}


def side (i : I) : Bool → Piece A p a
  | false => (P i).direct
  | true => (P i).opposite

def Joint (m : ℕ) (χ : Character k) (i : I) : Prop :=
  ∀ b, (side P i b).Active m b χ

def label (m : ℕ) (χ : Character k) : Option I :=
  if h : ∃ i, Joint P m χ i then some h.choose else none

theorem label_spec {χ : Character k} {i : I} (e : label P m χ = some i) :
    Joint P m χ i := by
  unfold label at e
  split at e
  next h => exact Option.some.inj e ▸ h.choose_spec
  next => contradiction

variable [NumberField k] [Fintype I] (hT : T.Positive)
    (hx : ∀ i, x i ∈ generated A p a k) (one : ∑ i, x i = 1)

include hT hx one in
theorem present {χ : Character k} (h : atLayer A p a (m+1) χ) :
    ∃ i, label P m χ = some i := by
  obtain ⟨i,h₁,h₂⟩ := pointpair P hT hx one h
  have t : ∃ i, Joint P m χ i := ⟨i,fun b => by cases b <;> assumption⟩
  exact ⟨t.choose,by rw [label,dite_eq_left t]⟩

include hT hx one in
theorem common {Ω : Type} (χ : Ω → Character k) (w : Ω)
    (h : atLayer A p a (m+1) (χ w))
    (e : ∀ v, label P m (χ v) = label P m (χ w)) :
    ∃ i, ∀ v, Joint P m (χ v) i := by
  obtain ⟨i,hi⟩ := present P hT hx one h
  exact ⟨i,fun v => label_spec P ((e v).trans hi)⟩

include hT hx one in
theorem rankGrid {t : ℕ} {z : ℝ}
    (F : Sampling.RankGrid A p m a l M t z (label P m)) (w : Fin l → Fin M) :
    ∃ i, ∀ v, Joint P m (F.χ v) i :=
  common P hT hx one F.χ w (F.layer w) (fun v => F.constant v w)

def full (m : ℕ) (χ : Character k) (b : Bool) : G → Y :=
  match label P m χ with
  | some i => (side P i b).coeCochain ((side P i b).value m b χ)
  | none => 0

omit [Fintype I] in
theorem full_eq {χ : Character k} {i : I}
    (e : label P m χ = some i) (b : Bool) :
    full P m χ b = (side P i b).coeCochain ((side P i b).value m b χ) := by
  rw [full,e]

variable (τ : Fin l → Fin M → GK k) (lists : Bool → Fin d → GK k)

abbrev Paint (I : Type) (A : AbVar k) (p a n l d : ℕ) [Fact p.Prime] :=
  Option I × (Bool → Palette A p a n l d)

omit [Algebra k ℂ] in
theorem finite_paint (n l d : ℕ) : Finite (Paint I A p a n l d) := by
  have := QAInterp.palette_finite A p a n l d
  unfold Paint
  infer_instance

def paint (m n : ℕ) (w : Fin l → Fin M) (χ : Character k) : Paint I A p a n l d :=
  (label P m χ,fun b => color ϖ τ (lists b) n w (full P m χ b))

omit [Fintype I] in
theorem read_eq {w v : Fin l → Fin M} {χ ξ : Character k} {i : I}
    (e : label P m χ = some i)
    (eq : paint P τ lists m n w χ = paint P τ lists m n v ξ) (b : Bool) :
    color ϖ τ (lists b) n w ((side P i b).value m b χ) =
      color ϖ τ (lists b) n v ((side P i b).value m b ξ) := by
  have e' : label P m ξ = some i := (congrArg Prod.fst eq.symm).trans e
  apply ((side P i b).color_iff τ (lists b) _ _ _ _).mp
  rw [← full_eq P e,← full_eq P e']
  exact congrFun (congrArg Prod.snd eq) b

end Choice
end QADuality
#print axioms QADuality.Choice.present
#print axioms QADuality.Choice.rankGrid
#print axioms QADuality.Choice.finite_paint
#print axioms QADuality.Choice.read_eq
