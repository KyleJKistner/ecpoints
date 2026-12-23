import MRField.MatchedTests

/-! # The choice of the character does not change either coordinate map or the pairing -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12600
namespace MRField.FinitePair
open QADuality
attribute [local instance 5000] QAInterp.pieceAdd QAInterp.pieceModule
open MRField Orbit SAV QAInterp MRChecks.Power MRScout.Lattice
open scoped Classical
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k) {p a : ℕ} [hp : Fact p.Prime]
open MRChecks.Power MRChecks.Scored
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
open MRScout MRScout.Tower MRScout.Reduction
namespace Matched
variable {u : Fraction.RatRing p (AddMonoid.End (Tors A p a k))}
    (P : Projection A T j u) (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)
    {t d : ℕ} (hd : 0 < d) (ctrl : Bounds.Control A T d)
    {s : ℕ} (I : Index P.first.operator s) (hi : I.Invariant (P.action φ hc))
    (ψ : GK k →* Indices p a) (hc' : IsLocallyConstant ψ) (hi' : I.Invariant (P.action ψ hc'))
local notation "F" => P.frame φ hc hd ctrl I hi
local notation "F'" => P.frame ψ hc' hd ctrl I hi'
local notation "C" => P.chart φ hc hd ctrl I hi
local notation "C'" => P.chart ψ hc' hd ctrl I hi'

theorem same_choice {X₀ : Type} {P₀ Q₀ : X₀ → Prop} (h : P₀ = Q₀)
    (hp : ∃ x, P₀ x) (hq : ∃ x, Q₀ x) : hp.choose = hq.choose := by
  subst Q₀
  rfl

theorem form_values (n : ℕ) (x y : Points p a (A.Point (AlgebraicClosure k))) :
    Correct.value A T j φ hc n x y = Correct.value A T j ψ hc' n x y := by
  let u := Correct.data A φ hc n
  let v := Correct.data A ψ hc' n
  have e := Steps.unique (Steps.onto A) u.one v.one
  have pick : (u.one.onto x).choose = (v.one.onto x).choose :=
    same_choice (congrArg (fun f : AddMonoid.End _ => fun z => f z = x) e) _ _
  exact congrArg (fun t => Normal.total (Correct.scalar A T j (p^(n+1))) t (u.two y).choose) pick

theorem same_family {S Z : Type} [AddCommGroup S] [AddCommGroup Z]
    {E₀ : AddMonoid.End S} (A₀ A₁ : Family E₀ Z)
    (b : A₀.b = A₁.b) : A₀ = A₁ := by
  cases A₀
  cases A₁
  simp only at b
  cases b
  rfl

theorem two_value (h : Nonempty (Coordinates P.second.operator I.operator)) :
    (F).two = h.some.reindex P.second.scale := by
  unfold Projection.frame MRScout.Lattice.Trace.summand Primary.frame
  rfl

theorem same_two : (F).two = (F').two := by
  let h : Nonempty (Coordinates P.second.operator I.operator) := ⟨C⟩
  exact (two_value P φ hc hd ctrl I hi h).trans (two_value P ψ hc' hd ctrl I hi' h).symm

theorem same_pairing : (F).pairing = (F').pairing := by
  apply same_family
  funext n x y
  have h := form_values (A := A) (T := T) (j := j) φ hc ψ hc' n
    ((F).one.back x).val (MRScout.Reflect.rev ((F).two.back y).val)
  exact h

theorem same_iso : (C).iso = (C').iso := by
  apply AddEquiv.ext
  intro x
  obtain ⟨z,rfl⟩ := P.second.scale.onto x
  have e := same_two P φ hc hd ctrl I hi ψ hc' hi'
  exact congrArg (fun r => r.out z)
    ((P.right_map φ hc hd ctrl I hi).symm.trans (e.trans (P.right_map ψ hc' hd ctrl I hi')))

theorem same_chart : (C) = (C') := by
  have he : ∀ i j : Coordinates P.second.operator I.operator, i.iso = j.iso → i = j := by
    rintro ⟨i,_⟩ ⟨j,_⟩ e
    change i = j at e
    subst j
    rfl
  exact he _ _ (same_iso P φ hc hd ctrl I hi ψ hc' hi')

end Matched
end MRField.FinitePair
#print axioms MRField.FinitePair.Matched.same_pairing
#print axioms MRField.FinitePair.Matched.same_iso
