import Bridge.RelativeDivision
import Bridge.RelativeRank
import Bridge.SignedRank

/-!
# Rank stability over a relative character layer

Let χ cut out F and let the preimage of the subgroup B cut out K.
An exponent test for the relative tuple Selmer group forces equality
of point ranks over F and K.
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

local notation "T" => torsion B E p
local notation "L" => rep B E p χ
local notation "S" => sel B E p χ

open ECPoints.Reduction ECPoints.Global.NorthBridge.Signed IntermediateField

variable (K F : IntermediateField ℚ QB)
  (top : ∀ g : GQ, g ∈ F.fixingSubgroup ↔ χ (.ofMul g) = 0)
  (old : ∀ g : GQ, g ∈ K.fixingSubgroup ↔ χ (.ofMul g) ∈ B)

include top old

omit [Fintype B] in
theorem field_le : K ≤ F := by
  have h : F.fixingSubgroup ≤ K.fixingSubgroup := by
    intro g hg
    exact (old g).mpr ((top g).mp hg ▸ B.zero_mem)
  exact (InfiniteGalois.fixedField_fixingSubgroup K).symm.trans_le
    ((fixedField_antitone h).trans_eq (InfiniteGalois.fixedField_fixingSubgroup F))

variable [Finite D] [NumberField F] [E.IsElliptic]
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (sur : Surjective χ)
include lc sur

theorem rank_of_level {k n : ℕ} (hk : 0 < k) (hlt : k * Fintype.card B < p.val ^ n)
    (kill : ∀ z : S, p.val ^ n • z = 0 → k • z = 0) :
    Module.rank ℤ ((variety E).Point F) = Module.rank ℤ ((variety E).Point K) := by
  have : Module.Finite ℤ (Pt (spread E F)) := finite_generation E F
  rw [points_rank,points_rank]
  let f := Pt.act (A := E) (inclusion (field_le B χ K F top old)).toRingHom
  have he : (into E F).comp f = into E K := by
    apply AddMonoidHom.ext
    intro x
    unfold into f
    rw [AddMonoidHom.comp_apply,Pt.act_act]
    rfl
  apply rank_of_division B (Tate.act E) χ f (into E F) (Pt.act_injective _)
    (Pt.act_injective _) sur _ _ hk hlt (signed_division B E p χ lc n k kill)
  · intro x hx
    rw [he,absolute_point_mem]
    exact fun g hg => hx _ ((old g).mp hg)
  · intro x
    rw [absolute_point_mem]
    exact forall_congr' fun g => imp_congr_left (top g)

theorem rank_of_bound {k : ℕ} (hk : 0 < k) (kill : ∀ z : S, k • z = 0) :
    Module.rank ℤ ((variety E).Point F) = Module.rank ℤ ((variety E).Point K) := by
  let t := k * Fintype.card B
  have ht : t < p.val ^ t :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left p.property.two_le _)
  exact rank_of_level B E p χ K F top old lc sur hk ht (fun z _ => kill z)

theorem rank_of_finite (h : Finite (S)) :
    Module.rank ℤ ((variety E).Point F) = Module.rank ℤ ((variety E).Point K) :=
  rank_of_bound B E p χ K F top old lc sur (Nat.card_pos (α := S))
    (fun _ => card_nsmul_eq_zero')

end ECPoints.RelativeTwist

#print axioms ECPoints.RelativeTwist.rank_of_level
#print axioms ECPoints.RelativeTwist.rank_of_bound
#print axioms ECPoints.RelativeTwist.rank_of_finite
