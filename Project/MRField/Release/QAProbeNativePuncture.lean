import MRField.Release.QAProbeNativeCompare
import MRField.Release.QAProbeNativeMenu
import MRField.Release.QACornerWindow

/-! Recover the equality on actual marked options from two windows,
without assuming the phase, a finite quotient, or a third option. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2850000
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

open MRScout.Orient MRScout.Orientation

variable (ξ : level δ 1 ≃+ W.V) (η : level δ' 1 ≃+ W.W)
    (model : Matches f kill X Y ξ η (D.val u v))

include model in
theorem recorded_single {menu : Catalogue K} (Q : D.CarriedSingle menu u v) :
    X.Recorded f kill Y (D.sites u v) Q.T Q.raw := by
  intro g
  exact (model.selected _ (incl h g)).symm.trans (Q.desc g).symm

variable [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]
    {hn : 1 < p^(m+1)} {menu : Catalogue K}
    (w₀ w₁ : F.Marked hn D.z (Catalogue.marks F menu))
    (sel₀ : Chosen w₀ p) (sel₁ : Chosen w₁ p)
    (px : QACorner.Point.Conditions k (Coeff.O p t) U₁)
    (py : QACorner.Point.Conditions k (Coeff.O p t) V₁)

local notation "q₀" => QACorner.point sel₀.point
local notation "q₁" => QACorner.point sel₁.point
local notation "S₀" => D.sites u v

include model in
theorem puncture (inc : menu.Includes D.singles) (hi : i ≠ 0) (odd : Odd p)
    (first : F.unmark hn D.z (Catalogue.marks F menu) w₀ = u D.z)
    (last : F.unmark hn D.z (Catalogue.marks F menu) w₁ = v D.z)
    (apart : F.prime (u D.z) ≠ F.prime (v D.z))
    (sx : Function.Surjective X.red) (sy : Function.Surjective Y.red)
    (paired : QACorner.Paired f L H (1+(#W.J+1)))
    (opp : ∀ g i, i ∈ W.J → B'.digit (QACorner.residue p t) g i =
      - B.digit (QACorner.residue p t) g i)
    (cx : B.continuous) (cy : B'.continuous)
    (slope : IsLocallyConstant (fun g => B.digit (QACorner.residue p t) g D.z))
    (sw : B.Switch (p^(m+1)) (F.χ (face F u v {D.z}) / F.χ u))
    (reg : X.Region f kill Y S₀ q₀ q₁ px py)
    (wx : X.Window q₀ q₁ px) (wy : Y.Window q₀ q₁ py) :
    D.reading u v (incl h (Catalogue.point F menu w₁)) =
    D.reading u v (incl h (Catalogue.point F menu w₀)) := by
  have src := X.region_source f kill Y S₀ q₀ q₁ px py reg
    (D.support u v odd) paired opp cx cy slope
  have ok : D.Single u v := ⟨model.build sx sy src⟩
  obtain ⟨Q⟩ := ok.carry inc hi
  have desc := D.recorded_single u v f kill X Y ξ η model Q
  obtain ⟨x₀,y₀,lx,ly⟩ := X.both f kill Y S₀ q₀ q₁ px py reg cx cy wx wy
  obtain ⟨anchor,fresh,away⟩ :=
    X.region_comparisons f kill Y S₀ x₀ y₀ q₀ q₁ px py reg src lx ly
  have ha : QACorner.Point.place k q₀ = F.prime (u D.z) :=
    sel₀.place.trans (congrArg F.prime first)
  have hb : QACorner.Point.place k q₁ = F.prime (v D.z) :=
    sel₁.place.trans (congrArg F.prime last)
  rw [ha,hb] at away
  rw [← Q.read w₁,← Q.read w₀]
  exact D.phase_eq u v f kill X Y x₀ y₀ w₀ w₁ Q.T sel₀ sel₁ Q.raw src desc sw first last apart
    anchor fresh (fun w h₀ h₁ => .inl (away w h₀ h₁))

end Design
end QAProbe.Native
#print axioms QAProbe.Native.Design.recorded_single
#print axioms QAProbe.Native.Design.puncture
