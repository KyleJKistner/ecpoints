import Bridge.PowerResidual
import Bridge.TupleCharacter
import Bridge.NorthTwisted

/-!
# First-layer residual tests inside any primitive order

A character with values in the subgroup of order p preserves each
block. Its residual test is exactly the ordinary order-p tuple test.
In particular the zero character gives the elliptic-curve Selmer group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6550
set_option synthInstance.maxHeartbeats 165000
namespace ECPoints.Global.NorthBridge.Higher
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Bar ContinuousFibre ResidualRows FibreSubgroup
open ECPoints.RelativeTwist (kernel Tuples translate toTuple)
open ECPoints.Curve ECPoints.Local.Points ECPoints.Local.Unramified
open Function Filter Topology
open scoped Fin.CommRing ECPoints.Tate Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℕ)
local notation "k" => ZMod p
local notation "N" => p.val^(a+1)
local notation "B" => kernel (pow_succ p.val a)

open ECPoints.RelativeTwist (blockIndex block_apply kernelIndex)
open ECPoints.PadicChart

local notation "H" => pow_succ p.val a
def bottomBlock : Fin p.val →+ Fin (N) := AddMonoidHom.mk'
  (fun i => (kernelIndex (H) i).val) (by
    intro i j
    apply Fin.ext
    change p.val^a * (i+j).val = ((kernelIndex (H) i).val + (kernelIndex (H) j).val).val
    rw [Fin.val_add,Fin.val_add]
    change p.val^a * ((i.val + j.val) % p.val) =
      (p.val^a * i.val + p.val^a * j.val) % (N)
    rw [← Nat.mul_add,pow_succ p.val a,Nat.mul_mod_mul_left])

theorem small_injective : Injective (bottomBlock p a) :=
  Subtype.val_injective.comp (kernelIndex (H)).injective

lemma small_shift (i : Fin (p.val^a)) (t r : Fin p.val) :
    blockIndex (H) (i,t-r) = blockIndex (H) (i,t) - bottomBlock p a r := by
  rw [block_apply,block_apply]
  change _ + bottomBlock p a (t-r) = _ + bottomBlock p a t - bottomBlock p a r
  rw [map_sub,add_sub_assoc]

variable (q : Nat.Primes) (α : Additive (North.GLoc q) →+ Fin p.val)

theorem space_small :
    space E p a q ((bottomBlock p a).comp α) = Twist.space E p q α := by
  apply Submodule.ext
  intro x
  obtain ⟨z,rfl⟩ := (placeBoundaries (localRep E p q) (𝓝)).mkQ_surjective x
  rw [principal,Twist.principal]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨RelativeTwist.block (H) w 0,fun g i => ?_⟩
    change Curve.localAction E q g (w.val (blockIndex (H) (0,i - α (.ofMul g)))) -
       w.val (blockIndex (H) (0,i)) = _
    rw [small_shift]
    exact hw _ _
  · rintro ⟨w,hw⟩
    let y := (RelativeTwist.blocks (H)).symm (fun _ => w)
    refine ⟨y,fun g i => ?_⟩
    obtain ⟨⟨r,t⟩,rfl⟩ := (blockIndex (H)).surjective i
    have ht (b : Fin p.val) : y.val (blockIndex (H) (r,b)) = w.val b :=
      congrFun (congrArg Subtype.val
        (congrFun ((RelativeTwist.blocks (H)).apply_symm_apply (fun _ => w)) r)) b
    rw [AddMonoidHom.comp_apply,← small_shift,ht,ht]
    exact hw g t

theorem space_zero : space E p a q 0 = kummerSpace E p q := by
  simpa using (space_small E p a q 0).trans (Twist.trivial_space E p q)

theorem tupleSel_small (χ : Additive North.GQ →+ Fin p.val) :
    tupleSel E p a ((bottomBlock p a).comp χ) = Signed.tupleSel E p χ := by
  unfold tupleSel Signed.tupleSel
  congr 1
  funext t
  exact space_small E p a t (χ.comp (MonoidHom.toAdditive (North.loc t)))

theorem tupleSel_zero : tupleSel E p a 0 = residualSel E p := by
  change (⨅ q, (space E p a q 0).comap (restrictAt E p q)) = _
  simp only [space_zero,residualSel]

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.space_small
#print axioms ECPoints.Global.NorthBridge.Higher.tupleSel_small
#print axioms ECPoints.Global.NorthBridge.Higher.tupleSel_zero
