import Bridge.SignedDivision
import Bridge.TupleTransfer
import Bridge.CurveRank

/-!
# From a bounded signed Selmer group to stability of the point rank

For the field cut out by the character, a single pair of bounds on the
exponent of the signed infinite Selmer group suffices. No residual
irreducibility, torsion stability, or uniform bound on Sha is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 200000

namespace ECPoints.Global.NorthBridge.Signed
open Selmer KummerPreimage Primitive Bar FibreSubgroup
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology
open ECPoints.PadicChart
open OAI.NumberTheory.RankCircuits.XL North

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
  (α : Additive GQ →+ Fin p.val)
local notation "A₀" => absoluteTuples E p
local notation "T₀" => absolutePrimary E p
local notation "M₀" => absoluteModule E p C
local notation "H₀" => absoluteRep E p C α
local notation "U₀" => absoluteTwist E p α
local notation "S₀" => absoluteSelWith E p C α

open ECPoints.Curve ECPoints.Reduction Reef IntermediateField

variable (F : IntermediateField ℚ QB)

omit [E.IsElliptic] in
theorem absolute_point_mem (P : Tate.Geom E) :
    P ∈ (into E F).range ↔ ∀ g ∈ F.fixingSubgroup, Tate.act E g P = P := by
  rw [← field_iff]
  constructor
  · intro h g hg
    exact Ramification.fixes_coordinates E F h hg
  · intro h
    rw [field_le,← InfiniteGalois.fixedField_fixingSubgroup F]
    constructor
    · exact (mem_fixedField_iff _ _).mpr (fun g hg =>
        (Pt.x_act _ _).symm.trans (congrArg Pt.x (h g hg)))
    · exact (mem_fixedField_iff _ _).mpr (fun g hg =>
        (Pt.y_act _ _).symm.trans (congrArg Pt.y (h g hg)))

omit [E.IsElliptic] in
theorem absolute_point_old (P : Tate.Geom E) (h : ∀ g, Tate.act E g P = P) :
    P ∈ ((into E F).comp (rational E F)).range := by
  obtain ⟨x,rfl⟩ := (absolute_point_mem E F P).mpr (fun g _ => h g)
  have h' := (Ramification.fixed_iff E _).mp h
  obtain ⟨w,hw⟩ := (field_bot F x).mp h'
  exact ⟨w,congrArg (into E F) hw⟩

variable [NumberField F] (lc : LC₁ (𝓝) (fun g => α (.ofMul g)))
   (sur : Surjective α) (ker : ∀ g : GQ, g ∈ F.fixingSubgroup ↔ α (.ofMul g) = 0)
include lc sur ker

theorem rank_of_signed_level {k n : ℕ} (hk : 0 < k) (hlt : k * p.val < p.val ^ n) :
    letI := M₀
    (∀ z : S₀, p.val ^ n • z = 0 → k • z = 0) →
    Module.rank ℤ ((variety E).Point F) = Module.rank ℤ ((variety E).Point ℚ) := by
  let := M₀
  intro kill
  have : Module.Finite ℤ (Pt (spread E F)) := finite_generation E F
  rw [points_rank,points_rank]
  apply Twist.rank_of_tuple_division (Tate.act E) α (rational E F) (into E F)
    (Pt.act_injective _) (Pt.act_injective _) sur (absolute_point_old E F) _ hk hlt
    (signed_division E p C α lc n k kill)
  intro x
  rw [absolute_point_mem]
  exact forall_congr' fun g => imp_congr_left (ker g)


theorem rank_of_signed_bound {k : ℕ} (hk : 0 < k) :
    letI := M₀
    (∀ z : S₀, k • z = 0) →
    Module.rank ℤ ((variety E).Point F) = Module.rank ℤ ((variety E).Point ℚ) := by
  let := M₀
  intro kill
  have hn : k * p.val < p.val ^ (k * p.val) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left p.property.two_le _)
  exact rank_of_signed_level E p C α F lc sur ker hk hn (fun z _ => kill z)

theorem rank_of_signed_exponent {r : ℕ} :
    letI := M₀
    (∀ z : S₀, C.π ^ r • z = 0) →
    Module.rank ℤ ((variety E).Point F) = Module.rank ℤ ((variety E).Point ℚ) := by
  let := M₀
  intro kill
  apply rank_of_signed_bound E p C α F lc sur ker (pow_pos p.property.pos r)
  intro z
  obtain ⟨w,hw⟩ := pow_dvd_pow_of_dvd (TateData.pi_divides_p C) r
  rw [← Nat.cast_smul_eq_nsmul J,Nat.cast_pow,hw,mul_comm,mul_smul,kill,smul_zero]

theorem rank_of_signed_finite :
    letI := M₀
    Finite (S₀) →
    Module.rank ℤ ((variety E).Point F) = Module.rank ℤ ((variety E).Point ℚ) := by
  let := M₀
  intro h
  exact rank_of_signed_bound E p C α F lc sur ker (Nat.card_pos (α := S₀))
    (fun _ => card_nsmul_eq_zero')

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.rank_of_signed_level
#print axioms ECPoints.Global.NorthBridge.Signed.rank_of_signed_exponent
#print axioms ECPoints.Global.NorthBridge.Signed.rank_of_signed_finite
