import Bridge.RelativeTuples
import Bridge.LocalTupleChart
import Selmer.AllPlacesInflation
import Mathlib.GroupTheory.Torsion

/-!
# The primary Selmer group on relative geometric tuples

This uses the actual absolute Galois group, the full geometric points,
and the signed translation action. Each local condition is principality
in the geometric relative tuples at the given finite place.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200

namespace ECPoints.RelativeTwist
open Function

variable {D : Type} [AddCommGroup D] (B : AddSubgroup D) [Fintype B]
open Selmer KummerPreimage Primitive Bar FibreSubgroup AllPlaces
open Filter Topology
open ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North Gal Reef

variable (E : WeierstrassCurve ℚ) (p : Nat.Primes) (χ : Additive GQ →+ D)
local notation "U₁" => action B (Tate.act E) χ
local notation "X" => Tuples B (Tate.Geom E)

abbrev torsion : AddSubgroup (X) := AddCommGroup.primaryComponent (X) p.val
local notation "T" => torsion B E p

def rep : GQ →* Module.End ℤ (T) where
  toFun g := (((U₁) g).comp (T).subtype |>.codRestrict (T) (fun x => by
    obtain ⟨n,h⟩ := x.property
    refine ⟨n,?_⟩
    exact (map_nsmul ((U₁) g) (p.val ^ n) x.val).symm.trans
      ((congrArg ((U₁) g) h).trans (map_zero _)))).toIntLinearMap
  map_one' := LinearMap.ext fun x => Subtype.ext
    (show (U₁) 1 x.val = x.val from by rw [map_one]; rfl)
  map_mul' g h := LinearMap.ext fun x => Subtype.ext
    (show (U₁) (g*h) x.val = (U₁) g ((U₁) h x.val) from by rw [map_mul]; rfl)

local notation "L" => rep B E p χ

theorem rep_val (g : GQ) (x : T) : ((L) g x).val = (U₁) g x.val := rfl

section Local

variable (q : Nat.Primes)

abbrev localChar := χ.comp (MonoidHom.toAdditive (loc q))

abbrev localAction := action B (Curve.localAction E q) (localChar χ q)

abbrev atPlace := toTuple B (Pt.act (A := E) (via q))

theorem local_compatible (g : GLoc q) (x : X) :
    atPlace B E q ((U₁) (loc q g) x) =
      localAction B E χ q g (atPlace B E q x) := by
  apply Subtype.ext
  funext i
  change Pt.act (via q) (((U₁) (loc q g) x).val i) = _
  rw [action_apply,localAction,action_apply]
  let z := x.val (i - χ (.ofMul (loc q g)))
  change Pt.act (via q) (Pt.act (loc q g : QB →+* QB) z) =
    Pt.act (g : QL q →+* QL q) (Pt.act (via q) z)
  rw [Pt.act_act,Pt.act_act]
  exact congrArg (fun f => Pt.act f z) (RingHom.ext (via_loc q g))

def embedding : Embedding ((L).comp (loc q)) (localAction B E χ q) where
  i := (atPlace B E q).comp (T).subtype
  injective := (toTuple_injective B (Pt.act_injective (A := E) (via q))).comp
    Subtype.val_injective
  act g x := local_compatible B E χ q g x.val

abbrev restriction :=
  pullH (L) ((L).comp (loc q)) (loc q) (fun _ => (continuous_loc q).continuousAt)
    (fun _ => rfl)

end Local

def sel : AddSubgroup (H1 (L) (𝓝)) :=
  ⨅ q : Nat.Primes, (Wild.kummer (embedding B E p χ q) (𝓝)).comap
    (restriction B E p χ q).toAddMonoidHom

theorem mem_sel (z : cycles (L) (𝓝)) :
    (boundaries (L) (𝓝)).mkQ z ∈ sel B E p χ ↔
      ∀ q : Nat.Primes, Principal (localAction B E χ q)
        (fun g => atPlace B E q (z.val (loc q g)).val) := by
  rw [sel,AddSubgroup.mem_iInf]
  apply forall_congr'
  intro q
  exact Wild.mem_kummer (E := embedding B E p χ q)
    (pullZ (L) ((L).comp (loc q)) (loc q)
      (fun _ => (continuous_loc q).continuousAt) (fun _ => rfl) z)

end ECPoints.RelativeTwist

#print axioms ECPoints.RelativeTwist.rep
#print axioms ECPoints.RelativeTwist.sel
#print axioms ECPoints.RelativeTwist.mem_sel
