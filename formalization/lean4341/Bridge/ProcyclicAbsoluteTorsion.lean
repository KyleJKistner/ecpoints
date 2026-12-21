import Bridge.ProcyclicAbsoluteSel

/-!
# Pointwise p-power torsion in absolute Selmer groups

Each continuous primary cocycle has one p-power bound for all its values.
Passing to classes yields the input for the contragredient scalar comparison.
The exponent may depend on the class.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 250000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology Boundary ContinuousFibre Normalize
open ECPoints.PadicChart
open OAI.NumberTheory.RankCircuits.XL
open KummerPreimage.Tower

variable (E : WeierstrassCurve ℚ) (p : Nat.Primes)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
local notation "A₀" => absoluteTuples E p
local notation "T₀" => absolutePrimary E p
local notation "O₀" => Cyclo.Data.integralOrder C p.property (Nat.card_zmod _)

open Bar FibreSubgroup AllPlaces
open OAI.NumberTheory.RankCircuits.XL Gal Reef
variable (α : Additive North.GQ →+ Fin p.val)
local notation "M₀" => absoluteModule E p C
local notation "H₀" => absoluteRep E p C α

section Bounds
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]

theorem absolute_cycle_bound :
    letI := M₀
    ∀ (L : G →* Module.End J (T₀)) (z : cycles L (𝓝)),
      ∃ n : ℕ, ∀ g, (p.val ^ n : ℕ) • z.val g = 0 := by
  let := M₀
  intro L z
  have prim (x : T₀) : ∃ n : ℕ, (p.val : J) ^ n • x = 0 := by
    obtain ⟨n,hn⟩ := x.property
    exact ⟨n,by rw [← Nat.cast_pow,Nat.cast_smul_eq_nsmul]; exact Subtype.ext hn⟩
  obtain ⟨n,hn⟩ := Wild.bounded (Twist.compact G) prim z.property.1
  exact ⟨n,fun g => by rw [← Nat.cast_smul_eq_nsmul J,Nat.cast_pow]; exact hn g⟩

theorem absolute_h1_p_primary :
    letI := M₀
    ∀ (L : G →* Module.End J (T₀)) (x : H1 L (𝓝)), ∃ n : ℕ, (p.val ^ n : ℕ) • x = 0 := by
  let := M₀
  intro L x
  obtain ⟨z,rfl⟩ := (boundaries L (𝓝)).mkQ_surjective x
  obtain ⟨n,hn⟩ := absolute_cycle_bound E p C L z
  exact ⟨n,by rw [← map_nsmul,show (p.val ^ n : ℕ) • z = 0 from Subtype.ext (funext hn),map_zero]⟩

end Bounds

variable [E.IsElliptic]

theorem absolute_sel_p_primary :
    letI := M₀
    ∀ x : absoluteSelWith E p C α, ∃ n : ℕ, (p.val ^ n : ℕ) • x = 0 := by
  let := M₀
  intro x
  obtain ⟨n,hn⟩ := absolute_h1_p_primary E p C (H₀) x.val
  exact ⟨n,Subtype.ext hn⟩

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.absolute_cycle_bound
#print axioms ECPoints.Global.NorthBridge.Signed.absolute_h1_p_primary
#print axioms ECPoints.Global.NorthBridge.Signed.absolute_sel_p_primary
