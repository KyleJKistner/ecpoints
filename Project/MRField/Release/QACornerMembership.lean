import MRField.Release.QACornerTransferSite
import MRField.Release.QACornerPanel
import MRField.Release.QACornerScaled

/-!
# The fixed and two-option tests after normalization

A proper panel vertex restricts to the working condition for any
character agreeing there. Neither option demands a witness for the
upper corner. Saturation removes the entire normalization exponent.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 9000
namespace QACorner.PanelData
open MRField MRField.Orbit MRScout.Lattice Finset
open MRChecks MRChecks.Interpolation MRChecks.Action MRChecks.Power
variable {K : Type} [Field K] {A : SAV.AbVar K}
    {p t : ℕ} [Fact p.Prime]
    {ι U : Type} [DecidableEq ι] [AddCommGroup U] [Module (Coeff.O p t) U]
    {z : ι} {J : Finset ι}
    {F : Facets (Coeff.pi p t) z J (SAV.GK K) U}
    {q : Readings (Coeff.pi p t) U (Change.D A p t K)}
    (P : PanelData A F q)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N} {l : ℕ}
    {β : DiscreteAction (SAV.GK K) N}
    (s : Scale (Primary.operator p (Change.D A p t K)) E l)
    {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    (r : Readings (Coeff.pi p t) V E)
    (complete : r.Complete) (sep : r.Separates)
local notation "π" => Coeff.pi p t
local notation "D" => insert z J
local notation "G" => SAV.GK K
local notation "φ" => PanelData.char P D
local notation "hc" => PanelData.lc P D
local notation "α" => Change.model A φ hc
local notation "ram" => ramified p t (pointAction A K) φ hc
local notation "u" => Readings.project q r ram s complete sep
local notation "χ" => PanelData.char P ∅
local notation "lc₀" => PanelData.lc P ∅
local notation "ram₀" => ramified p t (pointAction A K) χ lc₀
variable {h : ℕ} (d : Facets.Division F (Readings.project q r
    (ramified p t (pointAction A K) (P.char (insert z J)) (P.lc (insert z J)))
    s complete sep) h)
    [NumberField K] (i : Point)
    (θ : SAV.GK K →* Indices p t) (ht : IsLocallyConstant θ)
local notation "τ" => Point.map K i
local notation "old" => Kummer.working A θ ht s r i
local notation "new" => Kummer.working A φ hc s r i

theorem member {I : Finset ι} (hi : I ⊂ D) (same : ∀ g, P.char I (τ g) = θ (τ g)) :
    eval π (d.facets.atSite τ) I ∈ old := by
  exact d.transfer q r ram (ramified p t (pointAction A K) θ ht) s complete sep τ
    (Kummer.rule A θ ht i) (I := I) hi (P.local_test i («φ» := θ) ht (I := I) hi same)

theorem fixed (same : ∀ I ⊂ D, ∀ g, P.char I (τ g) = φ (τ g)) :
    d.facets.fixed τ new :=
  ⟨r.saturated (Kummer.projected A φ hc s i),fun I hi => P.member s r complete sep d i φ hc (I := I) hi (same I hi)⟩

theorem options (a : ι)
    (lo : ∀ I ⊂ D, a ∉ I → ∀ g, P.char I (τ g) = θ (τ g))
    (hi : ∀ I ⊂ D, a ∈ I → ∀ g, P.char I (τ g) = φ (τ g)) :
    d.facets.Options τ a old new where
  lo := r.saturated (Kummer.projected A θ ht s i)
  hi := r.saturated (Kummer.projected A φ hc s i)
  proper I sub := by
    by_cases ha : a ∈ I
    · rw [ite_eq_left ha]
      exact P.member s r complete sep d i φ hc (I := I) sub (hi I sub ha)
    rw [ite_eq_right ha]
    exact P.member s r complete sep d i θ ht (I := I) sub (lo I sub ha)

end QACorner.PanelData
#print axioms QACorner.PanelData.member
#print axioms QACorner.PanelData.fixed
#print axioms QACorner.PanelData.options
