import Bridge.CommonHistoryCap

/-!
# The reached comparison supplies Wins with the original full markings
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate


open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic
open CommonHistory
open scoped Topology

namespace PairSchedule

attribute [local instance] arrayStar ReadRing.finite ReadRing.module_finite

variable {p : Nat.Primes} {k j l d : ℕ} {I : Type}
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : ProfileChar p k)
    (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (r : Fin j × Fin l → ℕ)
    (U : Finset Nat.Primes) (η : ↥(earlier r q) → ProfileChar p k)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (odd : 2 < p.val)


open ECPoints.Curve.Record Marking FrobeniusAverage
open ECPoints.PowerLocal.Replacement
open ECPoints.Statement
variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    {n : ℕ} (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))
    (T : InertiaType ℓ C n k) (hk : k ≤ n)
    (B : Finset Nat.Primes) (z : B → Multiplicative (ZMod (p.val ^ (k+1))))
    (v : Nat.Primes) (α : ProfileChar p k) (V : ResidualMatrix p d)

local notation "P₀" => PairSchedule.Prior E χ q r U η b odd


/-- A direct condition on a right marked prime used with a fixed
exposed left character. No global completion enters this predicate. -/
def serves (t : Nat.Primes × G) : Prop :=
  ∃ h : orderOf t.2 ∣ t.1.val - 1,
    let β := ℓ.comp (Orientation.conductor.factor t.1 t.2 h)
    Auxiliary E p k B z t.1 β ∧ PrimitivePair E (β/α) v t.1 ∧
      (∀ i : B, ∀ g : North.GLoc i.val, (β/α) (North.loc i.val g) = 1) ∧
      Wins E χ q r U η b odd V (β/α) v t.1

local notation "G₀" => serves E χ q r U η b odd ℓ B z v α V

variable (A : Auxiliary E p k B z v α) (s : Finset Nat.Primes)
    (bad : ∀ t, IsBadPrime E p t → t ∈ s) (incl : B ⊆ s) (hv : v ∈ s)
    (x y : ℝ)

include T hk A bad incl hv in
theorem serves_iff {t : Nat.Primes × G}
    (ht : t ∈ slot E p k ℓ C B z s x y) :
    G₀ t ↔ ∀ h : Nonempty (P₀), (Packet.choose h).advances ℓ α v V t := by
  rcases t with ⟨w,g⟩
  obtain ⟨hw,_,hd,_⟩ := (mem_slot E B s z x y w g).mp ht
  have ne : v ≠ w := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hv)
  have hw' := actual_aux T hk E B s z x y bad incl ht hd
  constructor
  · rintro ⟨hd,_,_,_,win⟩ h
    exact ⟨hd,win h⟩
  · intro h
    refine ⟨hd,hw',Packet.primitive A hw' ne,Packet.fixed A hw',?_⟩
    intro prior
    obtain ⟨_,ha⟩ := h prior
    exact ha

include T hk A bad incl hv in
theorem serves_eq (prior : Nonempty (P₀)) :
    (slot E p k ℓ C B z s x y).filter G₀ =
    (slot E p k ℓ C B z s x y).filter ((Packet.choose prior).advances ℓ α v V) := by
  apply Finset.filter_congr
  intro t ht
  rw [serves_iff E χ q r U η b odd ℓ T hk B z v α V A s bad incl hv x y ht]
  exact ⟨fun h => h prior,fun h _ => h⟩

#print axioms serves_eq

end PairSchedule
end ECPoints.Conductor.HaarFinite
