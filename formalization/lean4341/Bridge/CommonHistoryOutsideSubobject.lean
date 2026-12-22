import Bridge.CommonHistoryOutsideDiagonal

/-!
# All Galois submodules in the Tamagawa normalization
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7900

namespace ECPoints.Conductor.HaarFinite.Outside
open ECPoints.Statement ECPoints.PowerLocal Tame
open OAI.NumberTheory.RankCircuits.XL North
open Function Filter
open scoped Classical Topology

variable {G : Type} [CommGroup G] [Fintype G] {X : ℝ}
  (p : Nat.Primes) (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

open ECPoints.CyclicRank ECPoints.Curve
open ECPoints.Global.NorthBridge ECPoints.Global.NorthBridge.Signed
open ECPoints.Global.RelativeVariety.Residues ECPoints.RelativeTwist.Prime
open Selmer.Primitive
open scoped ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (hi : (residual E p).IsIrreducible)
local notation "C₀" => Multiplicative (ZMod p.val)
local notation "λ₀" => MulEquiv.toMonoidHom (firstMap p)
variable (f : GQ →* Multiplicative (ZMod p.val))

open Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open ECPoints.PadicChart
open OAI.NumberTheory.RankCircuits.XL Gal Reef
local notation "D₀" => absoluteTuples E p
local notation "P₀" => absolutePrimary E p
local notation "W₀" => TupleLevel.pi p.val (ECPoints.Tate.Geom E)
local notation "R₀" => absoluteAction E p 0
local notation "V₀" => Leaf p

local notation "δ₀" => diagonal p E

/-- Every Galois-stable subgroup of the residual kernel. Additive
subgroups here are automatically vector spaces over the prime field. -/
def subobjects := {Q : AddSubgroup (P₀) // Q ≤ (omega p E).ker ∧
  ∀ g : GQ, ∀ x ∈ Q, (R₀) g x ∈ Q}

omit [E.IsElliptic] in
theorem subobjects_nonempty : Nonempty (subobjects p E) :=
  ⟨⟨⊥,bot_le,fun g x hx => by
    have hx0 : x = 0 := hx
    rw [hx0,map_zero]
    exact AddSubgroup.zero_mem _⟩⟩

variable (Q : subobjects p E)

def subrep : Subrepresentation (residual E p) where
  toSubmodule := AddSubgroup.toZModSubmodule p.val (Q.val.comap (δ₀))
  apply_mem_toSubmodule := by
    intro g v hv
    change (δ₀) (residual E p g v) ∈ Q.val
    rw [← diagonal_act]
    exact Q.property.2 g ((δ₀) v) hv

include hi

theorem alternatives : Q.val = ⊥ ∨ Q.val = (omega p E).ker := by
  rcases hi.eq_bot_or_eq_top (subrep p E Q) with h | h
  · left
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨v,rfl⟩ := diagonal_full p E x (Q.property.1 hx)
    have hv : v ∈ (subrep p E Q).toSubmodule := hx
    rw [h] at hv
    have vz : v = 0 := hv
    rw [vz,map_zero]
    exact AddSubgroup.zero_mem _
  · right
    apply le_antisymm Q.property.1
    intro x hx
    obtain ⟨v,rfl⟩ := diagonal_full p E x hx
    change v ∈ (subrep p E Q).toSubmodule
    rw [h]
    exact Submodule.mem_top

theorem quotient_map :
    ∃ u : AddMonoid.End (P₀), Surjective u ∧ u.ker = Q.val ∧
      (∀ x, u (omega p E x) = omega p E (u x)) ∧
      (∀ g x, u ((R₀) g x) = (R₀) g (u x)) := by
  rcases alternatives p E hi Q with h | h
  · exact ⟨AddMonoidHom.id _,fun x => ⟨x,rfl⟩, (show (AddMonoidHom.id _).ker = ⊥ from by ext; rfl).trans h.symm,
      fun _ => rfl, fun _ _ => rfl⟩
  · exact ⟨omega p E,omega_surjective p E,h.symm,fun _ => rfl,omega_act p E⟩

#print axioms quotient_map

end ECPoints.Conductor.HaarFinite.Outside
