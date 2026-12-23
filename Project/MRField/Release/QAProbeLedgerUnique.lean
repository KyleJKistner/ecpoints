import MRField.Release.QAProbeLedgerEquivariant
import MRField.Coherent

/-! The chosen action in the host pair is unique. Every action
satisfying the finite digit laws descends along the same quotient
map on the entire primary torsion group. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 14500
namespace QAProbe.Ledger.Model
open MRField.FinitePair MRField.FinitePair.Matched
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
variable {u : Fraction.RatRing p (AddMonoid.End (Tors A p a k))}
    (P : Projection A T j u) (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)
    {t d : ℕ} (hd : 0 < d) (ctrl : Bounds.Control A T d)

    (W : QAInterp.Working P.direct) {b₀ : ℕ}
    (M : Matched.Model P W.index b₀)
    (dyn : Matched.Dynamics P φ hc W M)
local notation "inv" => Reflect.locally φ hc
local notation "bk" => Transfer.quotient_back M.i M.J b₀

theorem same_out (g : GK k) (x : P.opposite.proj.e.range) :
    M.pass.out ((P.opposite.action φ⁻¹ inv).act g x) = dyn.β.act g (M.pass.out x) :=
  equivariant P.opposite M.pass bk φ⁻¹ inv (M.second P dyn.stable).rep (fun _ _ => rfl) dyn.act g x

private theorem equal_action {G₀ U : Type} [Group G₀] [TopologicalSpace G₀] [AddCommGroup U]
    (α β : DiscreteAction G₀ U) (eq : ∀ g x, α.act g x = β.act g x) : α = β := by
  have h : α.act = β.act := MonoidHom.ext fun g => AddMonoidHom.ext (eq g)
  cases α
  cases β
  dsimp only at h
  cases h
  rfl

private theorem same_quotient {G₀ U V₀ : Type} [Group G₀] [TopologicalSpace G₀]
    [AddCommGroup U] [AddCommGroup V₀]
    (f : U →+ V₀) (sur : Function.Surjective f)
    (a : DiscreteAction G₀ U) (α β : DiscreteAction G₀ V₀)
    (hα : ∀ g x, f (a.act g x) = α.act g (f x))
    (hβ : ∀ g x, f (a.act g x) = β.act g (f x)) : α = β := by
  apply equal_action
  intro g x
  obtain ⟨y,rfl⟩ := sur x
  exact (hα g y).symm.trans (hβ g y)

theorem unique (aux : Matched.Dynamics P φ hc W M) : dyn = aux := by
  have e : dyn.β = aux.β := same_quotient M.pass.out M.pass.onto (P.opposite.action φ⁻¹ inv)
    dyn.β aux.β (same_out P φ hc W M dyn) (same_out P φ hc W M aux)
  cases dyn
  cases aux
  dsimp only at e
  cases e
  rfl

end QAProbe.Ledger.Model
#print axioms QAProbe.Ledger.Model.same_out
#print axioms QAProbe.Ledger.Model.unique
