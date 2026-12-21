import Bridge.PowerIntrinsic
import Bridge.PowerOutside
import Bridge.NorthProfile

/-!
# Good inactive primes impose the unramified condition

For an unramified character at a selected prime q, factor through the
group unramified at q with unrestricted ramification elsewhere. No
assumption on a previously chosen finite support is necessary.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 205000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open ECPoints.Global.NorthBridge
open ECPoints.Local.Points
open Selmer Primitive ContinuousFibre ArithDual.Audit ResidualRows
open scoped Matrix Topology ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
open Module ECPoints.PrimePowerSwitch
open scoped Classical
variable (d : ℕ) (K : Coef.Model p.val (p.val^(d+1)))
  (α : North.GQ →* Multiplicative (ZMod (p.val^(d+1))))

local notation "W" => localSpace E p q d α
local notation "U" => Curve.unramifiedAt E p q
local notation "k" => ZMod p
local notation "A" => Higher.tupleSel E p d (decoded p d α)


variable (lcα : IsLocallyConstant α) (odd : 3 ≤ p.val)

include lcα in
theorem intrinsic_unramified (away : q ≠ p) (good : Ramification.Good E q)
    (hu : ¬ MarkedData.ramified q α) : (W) = (U) := by
  let s : Set Nat.Primes := {v | v ≠ q}
  have hs : Unramified s α := by
    intro v hv g hg
    have : v = q := by_contra fun h => hv h
    subst v
    exact by_contra fun hn => hu ⟨g,hg,hn⟩
  have hp : p ∈ s := Ne.symm away
  have hgood : ∀ v ∉ s, Ramification.Good E v := by
    intro v hv
    have : v = q := by_contra fun h => hv h
    exact this.symm ▸ good
  obtain ⟨χ,lc,hχ⟩ := exists_character p d α lcα hs
  have he : Higher.absolute p d χ = decoded p d α := by
    apply AddMonoidHom.ext
    intro g
    apply (cyclic p d).injective
    exact (hχ g.toMul).trans ((cyclic p d).apply_symm_apply (α g.toMul)).symm
  refine Eq.trans ?_ (Higher.outside_test E p d hp hgood (Coef.standard p.val d) χ lc q
    (fun h => h rfl))
  unfold Higher.localTest localSpace
  rw [← he]
  congr 1
  apply AddMonoidHom.ext
  intro g
  exact congrArg (fun v => χ (.ofMul v)) (loc_square s q g.toMul)


include odd in
theorem intrinsic_quiet (h : Quiet E p q) : (W) = (U) := by
  let := quiet_classes E p odd h
  apply Submodule.ext
  intro x
  rw [Subsingleton.elim x 0]
  exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)

include lcα odd in
theorem intrinsic_inactive (away : ¬ MarkedData.bad E p q)
    (inactive : q ∉ MarkedData.active E p α) : (W) = (U) := by
  have hp : q ≠ p := fun h => away (.inl h)
  have good : Ramification.Good E q := by_contra fun hn => away (.inr hn)
  by_cases ram : MarkedData.ramified q α
  · have hw := Nat.eq_zero_of_not_pos (show ¬ 0 < MarkedData.width E p q from
      fun h => inactive ⟨away,ram,h⟩)
    exact intrinsic_quiet E p q d α odd (PrimeSwitch.quiet_of_width p E hp good hw)
  · exact intrinsic_unramified E p q d α lcα hp good ram

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.intrinsic_unramified
#print axioms ECPoints.PowerLocal.intrinsic_inactive
