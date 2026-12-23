import MRField.Release.QACornerProper
import MRField.Release.QACornerImage
import MRField.Release.QACornerRetwist

/-!
# Projecting the punctured panel to a normalized lattice

Use the scale of the upper action throughout, including at the empty
vertex. Character change constructs the necessary action there. Only
divisibility of the proper coefficients is required for normalization.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3750000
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
def Integral (h : ℕ) := ∀ g, ∀ I ⊂ D, u (F.raw g I) ∈ multiples π h V

theorem integral_zero : P.Integral s r complete sep 0 := by
  exact fun g I _ => ⟨u (F.raw g I),by rw [pow_zero,one_smul]⟩

variable {h : ℕ} (act : Carries s (Primary.action p
    (Change.model A (P.char (insert z J)) (P.lc (insert z J)))) β)

def normalize (separate : q.Separates) (ok : P.Integral s r complete sep h) :
    Facets.Division F u h where
  reg := r.regularity sep
  base := r.motion ((Retwist.carries act χ lc₀).stable
    (Primary.stable p (Ramified.stable ram₀))) complete sep
  equiv g x := q.project_action r ram₀ s complete sep (Retwist.carries act χ lc₀)
    g (fun n => P.empty g n x)
  integral := ok
  precision g k I hi := by
    rw [P.exact_at separate g k hi,map_zero]
    exact Submodule.zero_mem _

variable (d : Facets.Division F (Readings.project q r
    (ramified p t (pointAction A K) (P.char (insert z J)) (P.lc (insert z J)))
    s complete sep) h)

include act in
theorem compatible (full : q.Complete) :
    r.Compatible d.facets β := by
  let a : G → Module.End (Coeff.O p t) U :=
    fun g => factor π (F.a g) D (z::J.toList) • F.base g
  let b : G → Module.End (Coeff.O p t) V :=
    fun g => factor π (F.a g) D (z::J.toList) • d.base g
  have e (g : G) (x : U) : u (a g x) = b g (u x) := by
    change u (factor π (F.a g) D (z::J.toList) • F.base g x) =
      factor π (F.a g) D (z::J.toList) • d.base g (u x)
    rw [map_smul,d.equiv]
  exact fun g n y =>
    (q.transfer_action r ram s complete sep full act a b e
      (P.action D (Subset.refl _)) g n y).symm

theorem normalized_continuous : d.facets.continuous :=
  d.continuous P.continuous

end QACorner.PanelData
#print axioms QACorner.PanelData.integral_zero
#print axioms QACorner.PanelData.normalize
#print axioms QACorner.PanelData.compatible
#print axioms QACorner.PanelData.normalized_continuous
