import Bridge.PowerResult
import Bridge.ProcyclicPowerDual
import Bridge.ProcyclicPowerInduced
import Bridge.IntegralSpecialize

/-!
# One integral group-ring matrix for every prime-power specialization

Compatible finite choices are unnecessary. The finite presentations and
the geometric labels determine a single matrix by simultaneous adic
approximation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8400

namespace ECPoints.Global.NorthBridge.Higher
open OAI.NumberTheory.RankCircuits.XL North
open Selmer Selmer.Primitive Selmer.KummerPreimage Selmer.Normalize
open Selmer.SwitchRing Selmer.SwitchRing.Frame Matrix
open Function Filter Topology PrimePowerSwitch RelativeTwist
open scoped Classical Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℕ)
  (K : Coef.Model p.val (p.val ^ (a+1))) {ι : Type} [Fintype ι] [DecidableEq ι]
  (β : (ι → Fin (p.val^(a+1))) → Additive GQ →+ Fin (p.val^(a+1)))
  (d : ℕ) (odd : 3 ≤ p.val)
local notation "C" => K.C
local notation "N" => p.val ^ (a+1)
local notation "G" => Switches ι (N)
local notation "R" => GroupRing K.A (G)
local notation "B₀" => RelativeTwist.kernel (pow_succ p.val a)

def Geometric (odd : 3 ≤ p.val) : Prop :=
  ∃ Δ : Matrix (Fin d) (Fin d) (R), Δᴴ = -Δ ∧
    Δ.map (Selmer.SwitchRing.residue (G) K.C.ρ) = 0 ∧
    ∀ e : ι → Fin (N),
      let Y := Δ.map (specialize K.C.root e)
      Yᴴ = -Y ∧ (∀ i j, K.C.π ∣ Y i j) ∧
      Nonempty (RelativeVariety.Model E p a (β e)) ∧
      ∀ D : RelativeVariety.Model E p a (β e),
        letI := D.dualModule K odd
        Nonempty (Coker Y ≃ₗ[K.A] (D.variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))

theorem integral (all : ∀ (m : ℕ) (hm : 0 < m), Matrices E p a K β hm d)
    (cont : ∀ e, LC₁ (𝓝) (fun g => β e (.ofMul g))) : Geometric E p a K β d odd := by
  choose A sk red spec using fun n => all (n+1) (Nat.succ_pos n)
  obtain ⟨Δ,approx⟩ := Adic.approximate (C) A K.complete
  have skew := approx.skew sk
  have min₀ := approx.minimal red
  refine ⟨Δ,skew,min₀,fun e =>
    ⟨?_,?_,⟨RelativeVariety.modelAll E p a (β e) (cont e)⟩,fun D => ?_⟩⟩
  · ext i j
    rw [conjTranspose_apply,map_apply,← specialize_star _ _ (C).unitary,
      ← conjTranspose_apply,skew,neg_apply,map_neg,neg_apply,map_apply]
  · have comp : (C).ρ.comp (specialize (C).root e) = Selmer.SwitchRing.residue (G) (C).ρ :=
      specialize_residue ((Nat.irreducible_iff_nat_prime _).mpr p.property)
        (rfl : (N) = p.val ^ (a+1)) (ZMod.natCast_self p) _ _
    intro i j
    apply ((C).kernel _).mp
    change ((C).ρ.comp (specialize (C).root e)) (Δ i j) = 0
    rw [comp]
    exact congrFun (congrFun min₀ i) j
  · let := RelativeTwist.selModule E p a (β e) K
    let V := RelativeTwist.sel (B₀) E p (β e)
    let := Characters.contragredient p.val K.A V
    let := D.dualModule K odd
    have sep := Characters.periodic_separated p.val a K V
      (RelativeTwist.sel_primary E p (B₀) (β e))
    obtain ⟨iso⟩ := Adic.Approximates.present e approx K.complete sep (fun n => (spec n e).2.2)
    exact ⟨iso.trans (D.dualEquiv K odd)⟩

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.integral
