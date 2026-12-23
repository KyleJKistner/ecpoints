import MRField.Release.QAProbePullback
import MRField.Release.QACornerReference
import MRField.Release.QACornerTower

/-! A direct bridge from the §6 projections, including those issued
from the normalized §2 component readings, to the old crossed law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
namespace QAProbe.LevelSide
open MRField MRField.Arch MRScout MRScout.Tower MRScout.Reduction MRScout.Scalar
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open ECPoints.Global Finset Local QACorner

variable {k : Type} [Field k] [NumberField k]
    {M : Type} [AddCommGroup M] {δ : AddMonoid.End M}
    {p t : ℕ} [Fact p.Prime] (kill : ∀ x : level δ 1, p • x = 0)
    {ρ : DiscreteAction (SAV.GK k) M} {L : ρ.stable δ}
    {ι U V : Type} [DecidableEq ι] {z : ι} {J : Finset ι}
    [AddCommGroup U] [Module (Coeff.O p t) U] [AddCommGroup V]
    {F : Facets (Coeff.pi p t) z J (SAV.GK k) U} (X : Projection F L)
    (ξ : level δ 1 ≃+ V)

local notation "G₀" => GK (number k)
local notation "φ" => MulEquiv.toMonoidHom (MulEquiv.symm (Arch.group k))

omit [NumberField k] in
theorem onto (q : Readings (Coeff.pi p t) U δ) (e : q.Compatible F ρ) :
    Function.Surjective (q.projection L e).red := by
  intro v
  obtain ⟨x,hx⟩ := q.surjective 1 v
  exact ⟨x,(q.first L e x).trans hx⟩

variable (sur : Function.Surjective X.red)
include kill

def make (kill : ∀ x : level δ 1, p • x = 0) (sur : Function.Surjective X.red) :
    Side G₀ (Coeff.pi p t) p z J V :=
  letI := AddCommGroup.zmodModule kill
  letI := action (level.action 1 L)
  letI := action (level.action (1+(#J+1)) L)
  Pullback.side φ X.levels ξ.toAddMonoidHom ξ.injective sur

theorem read (g : G₀) {I : Finset ι} (hi : I ⊆ J) :
    (make X ξ kill sur).read ((make X ξ kill sur).cochain g) I =
    ξ (X.table ((group k).symm g) I) :=
  (make X ξ kill sur).read_old g hi

theorem continuous (lc : F.continuous) :
    IsLocallyConstant (make X ξ kill sur).cochain := by
  let := AddCommGroup.zmodModule kill
  let := action (level.action 1 L)
  let := action (level.action (1+(#J+1)) L)
  exact Pullback.continuous φ X.levels ξ.toAddMonoidHom ξ.injective sur
    (continuous_back k) lc

theorem inertia {S : Set (FinPlace (number k))}
    (quiet : X.oldQuiet kill S) {q : Nat.Primes}
    (e : qbar →+* Qpbar q) (out : finPlace (number k) e ∉ S)
    {g : G₀} (hg : g ∈ inertiaAt (number k) e) :
    (make X ξ kill sur).cochain g = 0 := by
  obtain ⟨a,ha,rfl⟩ := hg
  exact quiet e out a ha

theorem switches (τ : ι → G₀) (c : ι → ℤ)
    (base : ∀ i u, X.red (F.base ((group k).symm (τ i)) u) = X.red u)
    (slope : ∀ i, ∀ j ∈ J, F.digit (QACorner.residue p t) ((group k).symm (τ i)) j =
      if j = i then (c i : ZMod p) else 0) :
    (make X ξ kill sur).Switches τ c :=
  ⟨base,slope⟩

end QAProbe.LevelSide
#print axioms QAProbe.LevelSide.onto
#print axioms QAProbe.LevelSide.read
#print axioms QAProbe.LevelSide.continuous
#print axioms QAProbe.LevelSide.inertia
#print axioms QAProbe.LevelSide.switches
