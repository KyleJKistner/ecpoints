import MRField.Release.QACornerInterpolant
import MRField.Release.QACornerQuiet
import MRField.Release.QACornerPanel

/-! # The normalized profile is determined by the projection and the proper integrality flags -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8700
namespace QACorner.Grid
open OAI.NumberTheory.Transcendence.Arith.CFT
open MRField MRField.Orbit Finset QAInterp
open MRChecks.Power MRChecks.Interpolation
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    {p t m l M : ℕ} [hp : Fact p.Prime]
    (F : QAInterp.Grid K p m t l M) (u v : Fin l → Fin M)
    (b : Bool) (z : Fin l) (J : Finset (Fin l))
local notation "G" => SAV.GK K
local notation "π" => Coeff.pi p t
local notation "T" => QAInterp.Trace A p t
local notation "D" => insert z J
local notation "η" => atVertex F u v b
local notation "sig" => actSign p t b
local notation "B" => QAInterp.base F u v sig (actionOn A p t)
local notation "q" => trace A p t
local notation "a" => QAInterp.slope F u v sig

open MRScout.Lattice
variable {A F u v b z J} (P : Interpolant A F u v b z J)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N} {c : ℕ}
    (β : DiscreteAction (SAV.GK K) N)
    (s : Scale (Primary.operator p (Change.D A p t K)) E c)
    {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    (r : Readings (Coeff.pi p t) V E)
local notation "ram" => ramified p t (pointAction A K) (η D) (lc F u v b D)
local notation "α" => Change.model A (η D) (lc F u v b D)

structure Adjustment (h : ℕ) : Prop where
  carry : Carries s (Primary.action p α) β
  full : r.Complete
  sep : r.Separates
  integral : P.panel.Integral s r full sep h

variable {P β s r} {h : ℕ} (U : Adjustment P β s r h)
local notation "map₀" => Readings.project q r ram s (Adjustment.full U) (Adjustment.sep U)

def Adjustment.division : Facets.Division P.facets map₀ h :=
  P.panel.normalize s r U.full U.sep U.carry (limit A p t).separate U.integral

local notation "div₀" => Adjustment.division U
local notation "C" => Facets.Division.facets div₀

theorem Adjustment.compatible : r.Compatible C β :=
  P.panel.compatible s r U.full U.sep U.carry U.division (limit A p t).complete

theorem Adjustment.profile : Profile A η (lc F u v b D) (lc F u v b ∅) C s r :=
  P.panel.profile s r U.full U.sep U.division P.edges

theorem Adjustment.off : OffTest A η C :=
  P.panel.off_test s r U.full U.sep U.division

theorem Adjustment.switch (bound : t ≤ m) :
    (C).Switch (p^(m+1)) (F.χ (vertex u v {z}) / F.χ (vertex u v ∅)) := by
  refine ⟨fun g => η ∅ g / η {z} g,fun g => edge_coordinate F u v b g z,?_⟩
  have ho := F.order (vertex u v ∅)
  have hn := F.order (vertex u v {z})
  cases b
  · right
    intro g
    change asRoot (Character.rotation ho g / Character.rotation hn g) ^ (p^t) = _
    rw [ratio_power ho hn bound]
    simp only [Char.div_apply,div_pow,inv_div]
  left
  intro g
  change asRoot ((Character.rotation ho g)⁻¹ / (Character.rotation hn g)⁻¹) ^ (p^t) = _
  rw [inv_div_inv]
  exact ratio_power hn ho bound g

end QACorner.Grid
#print axioms QACorner.Grid.Adjustment.division
#print axioms QACorner.Grid.Adjustment.compatible
#print axioms QACorner.Grid.Adjustment.profile
#print axioms QACorner.Grid.Adjustment.off
#print axioms QACorner.Grid.Adjustment.switch
