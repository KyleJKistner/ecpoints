import Bridge.PrimeTheorem
import Bridge.EulerAll
import Bridge.UnramifiedRank
import Selmer.FramePair

/-!
# Local ranks in any residual two-column frame

The determinant formula alone gives the fixed-vector correction and
the single extra dimension of the positive half required above p.
No identification of the twisted and untwisted Kummer images is used.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 7800

namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open scoped Topology
attribute [local instance] factInterp
open OAI.NumberTheory.Transcendence.Modularity.Def (SESUpgrade)
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP (D)
open Selmer.SwitchRing.Frame ResidualRows ContinuousFibre ArithDual


variable (p : Nat.Primes)
local notation "k" => ZMod p
local notation "V" => Two → k

abbrev columns : Curve.Coordinates p := LinearEquiv.finTwoArrow k k

theorem columns_dim : finrank k (V) = 2 := by
  rw [(columns p).finrank_eq,finrank_prod,Module.finrank_self]

abbrev dual := Curve.duality p (columns p)

section
variable {G : Type} [Group G] (μ : Representation (ZMod p) G (Two → ZMod p))

def probe : Probe.Frame μ where
  b := columns p
  ρ := (Curve.planeTransport p (columns p)).toMonoidHom.comp μ.asGroupHom
  act g x := by
    change columns p (μ g x) = columns p (μ g ((columns p).symm (columns p x)))
    rw [LinearEquiv.symm_apply_apply]

end

variable [StarRing (ZMod p)] [TrivialStar (ZMod p)]

theorem dual_apply (x y : V) : dual p x y = (form k).pair x y := by
  change x 0 * y 1 - x 1 * y 0 = x 0 * star (y 1) - x 1 * star (y 0)
  rw [star_trivial,star_trivial]

variable (q : Nat.Primes) (μ : Representation (ZMod p) (GQp q) (Two → ZMod p))
  (act : LC₁ (𝓝) μ)
  (sim : ∀ g x y, (form (ZMod p)).pair (μ g x) (μ g y) =
    ((Curve.atPrime p q).w g).val * (form (ZMod p)).pair x y)
local notation "b" => Curve.atPrime p q

omit [TrivialStar (ZMod p)] in
include sim in
theorem local_det : μ.ker ≤ (b).T.ker := by
  intro g hg
  have he : μ g = 1 := MonoidHom.mem_ker.mp hg
  have h := sim g (Pi.single 0 1) (Pi.single 1 1)
  rw [he] at h
  have hw : ((b).w g).val = 1 :=
    mul_right_cancel₀ nonzero (h.symm.trans (one_mul _).symm)
  change (b).T g = 1
  apply LinearMap.ext
  intro x
  change ((b).w g).val * x = x
  rw [hw,one_mul]


omit [TrivialStar (ZMod p)] in
include act sim in
theorem local_defect (odd : 2 < p.val) : D (b).deg μ = 0 := by
  have lc := (IsLocallyConstant.iff_eventually_eq _).mpr act
  by_cases h : p = q
  · subst q
    exact Local.Classes.plane (p.property.odd_of_ne_two (by omega)) lc (columns_dim p)
  exact Local.Euler.plane_zero (b) (fun a => h (Subtype.ext a))
    (Arithmetic.two_ne_zero odd) lc (probe p μ) (local_det p q μ sim)

section
variable {r t : ℕ} [Fact r.Prime] [Fact t.Prime]
  {F W : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [AddCommGroup W] [Module (ZMod r) W] [Finite W] (a : ECPoints.Local.FieldBase r t F)
  {ρ : Representation (ZMod r) F W} (B : W ≃ₗ[ZMod r] Module.Dual (ZMod r) W)
  (hs : ∀ g x y, B (ρ g x) (ρ g y) = a.T g (B x y))
  (lc : IsLocallyConstant ρ)

include hs lc in
theorem plane_euler (dim : finrank (ZMod r) W = 2) (zero : D a.deg ρ = 0) :
    finrank (ZMod r) (PlaceH1 ρ (𝓝)) =
      2 * (finrank (ZMod r) (LinearMap.ker (FibreSubgroup.principal ρ)) + a.deg) := by
  have h₂ := (Local.Euler.fixedEquiv a B hs lc).finrank_eq.trans
    (Local.Top.top_dim a SESUpgrade.assemblyStep lc).symm
  rw [ker_eq lc] at h₂
  rw [Local.Euler.rank a B hs lc dim zero,Local.Unramified.ker_principal,h₂]

end

include act sim in
theorem plane_rank (odd : 2 < p.val) :
    finrank k (PlaceH1 μ (𝓝)) =
      2 * (finrank k (LinearMap.ker (FibreSubgroup.principal μ)) + if p = q then 1 else 0) := by
  have lc := (IsLocallyConstant.iff_eventually_eq _).mpr act
  have h (g : GQp q) (x y : V) : dual p (μ g x) (μ g y) = (b).T g (dual p x y) := by
    rw [dual_apply,dual_apply,sim]
    rfl
  rw [← degree_at p q]
  exact plane_euler (b) (dual p) h lc (columns_dim p) (local_defect p q μ act sim odd)

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.plane_rank
