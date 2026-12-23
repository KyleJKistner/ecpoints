import MRField.Release.QAProbeShapeSource
import MRField.Release.QAProbeSwitchChar
import MRField.Release.QACornerHost

/-! The signed local term of an actual marked option for the
normalized tables. This uses the §6 comparison on a single probe. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8400
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains MRChecks.Primitive
open Panel MRField.Orbit
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)

open Inflation
open MRScout MRScout.Tower MRScout.Scalar MRScout.Reduction
namespace Design
variable (D : Design F W) (u v : F.Vertex)
    {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {δ : AddMonoid.End M} {δ' : AddMonoid.End N} {d : ℕ}
    {tower : Family δ (Additive (AlgebraicClosure k)ˣ)} (f : Cover tower δ' d)
    (kill : ∀ x : level δ 1, p • x = 0)
    {ρ : DiscreteAction (SAV.GK k) M} {σ : DiscreteAction (SAV.GK k) N}
    {L : ρ.stable δ} {H : σ.stable δ'}
    {U₁ V₁ : Type} [AddCommGroup U₁] [Module (Coeff.O p t) U₁]
    [AddCommGroup V₁] [Module (Coeff.O p t) V₁]
    {B : QACorner.Facets (Coeff.pi p t) D.z W.J (SAV.GK k) U₁}
    {B' : QACorner.Facets (Coeff.pi p t) D.z W.J (SAV.GK k) V₁}
    (X : QACorner.Projection B L) (Y : QACorner.Projection B' H)

open Topology MRScout.Orient MRScout.Orientation
open ECPoints.Global ECPoints.Global.Cyclic ECPoints.Global.Procyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization
open MRScout.MulBar MRScout.Site MRScout.UnitLocal

variable (x₀ : X.Solution kill) (y₀ : Y.Solution (Residue.dual_exponent f kill))
    {hn : 1 < p^(m+1)} {menu : Menu K (p^(m+1))} {j₀ : ℕ} {R : ℝ}
    (w : F.Marked hn D.z menu) (T : Probe F menu j₀ R) (sel : Chosen w p)
    (a₀ : T.D → ZMod p)
local notation "S₀" => D.sites u v
local notation "Z₀" => Across.archive (MRScout.Digit.corrected f H
  (X.delta (X.rep kill x₀)) (Y.up (Y.rep (Residue.dual_exponent f kill) y₀))
  (X.correction f kill Y S₀))

theorem omitted_mark : finPlace (Arch.number k) sel.point ∉ D.sites u v := by
  rw [sel.place]
  exact D.test_out u v (.inl rfl) (F.unmark hn D.z menu w)

theorem signed_term (src : X.Source f kill Y S₀) (desc : X.Recorded f kill Y S₀ T a₀)
    (test : X.Test f kill Y x₀ y₀ sel.point)
    {η : GK (Arch.number k) →* Multiplicative (ZMod p)} {lc : LC₁ (𝓝) η}
    {ψ : Hecke (Arch.number k)} {sgn : ℤ}
    (ma : Match (galCharacter η lc) (ψ ^ (p^(m+1)/p)))
    (he : Ray.reading (F.prime (F.unmark hn D.z menu w)) ψ =
      Ray.reading (F.prime (F.unmark hn D.z menu w)) (r.each (F.unmark hn D.z menu w)) ^ sgn)
    (a : ZMod p) (ratio : ∀ g : SAV.GK k,
      B.digit (QACorner.residue p t) g D.z =
        a * (η (Arch.group k g)).toAdd) :
    AnyPlace.term sel.point Z₀ (sgn : ZMod p) (a * a₀ (T.read w).val) :=
  probe_term w T sel (fun y => a * a₀ y) ma he
    (X.reading_inertia f kill Y S₀ w T sel a₀ src desc (D.omitted_mark u v w sel) a)
    (X.reading_powers f kill Y S₀ x₀ y₀ w T sel a₀ src desc test a)
    (X.at_mark f kill Y S₀ x₀ y₀ w T sel a₀ η desc test a ratio)

end Design
end QAProbe.Native
#print axioms QAProbe.Native.Design.omitted_mark
#print axioms QAProbe.Native.Design.signed_term
