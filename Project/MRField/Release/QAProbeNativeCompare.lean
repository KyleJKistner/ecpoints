import MRField.Release.QAProbeNativeTerm

/-! Equality of the two Probe readings from the §6 corrected
equations with the two local comparisons. The punctured samples need
no favorable monochromatic rectangle at the missing vertex. -/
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
    (w₀ w₁ : F.Marked hn D.z menu) (T : Probe F menu j₀ R)
    (sel₀ : Chosen w₀ p) (sel₁ : Chosen w₁ p)
    (a₀ : T.D → ZMod p)
local notation "S₀" => D.sites u v
local notation "Z₀" => Across.archive (MRScout.Digit.corrected f H
  (X.delta (X.rep kill x₀)) (Y.up (Y.rep (Residue.dual_exponent f kill) y₀))
  (X.correction f kill Y S₀))

theorem phase_eq (src : X.Source f kill Y S₀) (desc : X.Recorded f kill Y S₀ T a₀)
    (sw : B.Switch (p^(m+1)) (F.χ (face F u v {D.z}) / F.χ u))
    (first : F.unmark hn D.z menu w₀ = u D.z) (last : F.unmark hn D.z menu w₁ = v D.z)
    (apart : F.prime (u D.z) ≠ F.prime (v D.z))
    (anchor : X.Test f kill Y x₀ y₀ sel₀.point)
    (fresh : X.Test f kill Y x₀ y₀ sel₁.point)
    (away : ∀ w, w ≠ F.prime (u D.z) → w ≠ F.prime (v D.z) →
      AnyPlace.zeroAt w Z₀ ∨ MRScout.UnitLocal.unramified (pointAt w) Z₀) :
    a₀ (T.read w₁).val = a₀ (T.read w₀).val := by
  let z := face F u v {D.z}
  have same : z D.z = v D.z := by simp [z,face]
  have ne : F.prime (u D.z) ≠ F.prime (z D.z) := by rwa [same]
  have place₀ := sel₀.place.trans (congrArg F.prime first)
  have place₁ := sel₁.place.trans (congrArg F.prime last)
  have distinct : finPlace (Arch.number k) sel₀.point ≠ finPlace (Arch.number k) sel₁.point := by
    rwa [place₀,place₁]
  obtain ⟨η,lc,ma,eq⟩ := match_change F D.z u z
  have ec (g : G₀) : tateChar p (η g).toAdd = (F.χ z / F.χ u) ((Arch.group k).symm g) ^
      (p^(m+1)/p) := by
    simpa only [MulEquiv.apply_symm_apply] using eq ((Arch.group k).symm g)
  obtain ⟨c₁,nz,ratio⟩ := B.mark sw η ec
  have old : AnyPlace.term sel₀.point Z₀ (-1) (c₁ * a₀ (T.read w₀).val) := by
    have e : Ray.reading (F.prime (F.unmark hn D.z menu w₀)) (quotientChar F u z) =
        Ray.reading (F.prime (F.unmark hn D.z menu w₀))
          (r.each (F.unmark hn D.z menu w₀)) ^ (-1 : ℤ) := by
      rw [first]
      exact sign_first F D.z u z ne
    simpa only [Int.cast_neg,Int.cast_one] using
      D.signed_term u v f kill X Y x₀ y₀ w₀ T sel₀ a₀ src desc anchor ma e c₁ ratio
  have new : AnyPlace.term sel₁.point Z₀ 1 (c₁ * a₀ (T.read w₁).val) := by
    have e : Ray.reading (F.prime (F.unmark hn D.z menu w₁)) (quotientChar F u z) =
        Ray.reading (F.prime (F.unmark hn D.z menu w₁))
          (r.each (F.unmark hn D.z menu w₁)) ^ (1 : ℤ) := by
      rw [last,← same]
      exact sign_last F D.z u z ne
    simpa only [Int.cast_one] using
      D.signed_term u v f kill X Y x₀ y₀ w₁ T sel₁ a₀ src desc fresh ma e c₁ ratio
  apply mul_left_cancel₀ nz
  apply sub_eq_zero.mp
  exact MRScout.Digit.phase f kill L H (X.delta (X.rep kill x₀))
    (Y.up (Y.rep (Residue.dual_exponent f kill) y₀)) (X.correction f kill Y S₀)
    sel₀.point sel₁.point (by decide : 0 < 1) src.support.odd
    (X.equations f kill Y S₀ x₀ y₀ src) distinct old new
    (fun w ha hb => away w (by rwa [place₀] at ha) (by rwa [place₁] at hb))

end Design
end QAProbe.Native
#print axioms QAProbe.Native.Design.phase_eq
