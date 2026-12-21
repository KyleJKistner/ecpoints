import Bridge.PowerReplacementSilentRestore

/-!
# Recovering all variable primes from a marked character

At a width-two interval the full generator is read at exactly the
chosen prime. At primes in no varying interval the original inertia
is unchanged, including the wild prime.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}

namespace ConductorBands
variable {J : ConductorBands E m ℓ}
namespace SilentBand
variable (P : J.SilentBand) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)
variable {X : ℝ}

variable (x : P.Draw y odd)
local notation "A₀" => RankStratum.A (J.model y odd)
local notation "v₀" => ArrayData.place (A₀) (P.core y odd x)
local notation "q₀" => Subtype.val (Prod.fst (Prod.snd x))

theorem read_in_band (i : Fin m) {q : Nat.Primes} (hq : q ∈ (J.band i).primes) :
    Tame.read (P.assembled y odd x) q =
      if q = (x.1.1 i).val then (x.1.2 i).val else 1 := by
  by_cases h : q = (x.1.1 i).val
  · subst q
    rw [ite_eq_left rfl]
    exact P.slot_read y odd x i
  have miss : q ∉ Set.range (v₀) := by
    rintro ⟨j,e⟩
    by_cases hi : i = j
    · subst j
      exact h e.symm
    exact Finset.disjoint_left.mp (J.disjoint _ _ hi) hq (e ▸ J.place_inside y odd _ j)
  have ne : q ≠ q₀ := by
    intro e
    exact Finset.disjoint_left.mp (P.separate i) (Finset.mem_filter.mp x.2.1.property).1 (e ▸ hq)
  rw [ite_eq_right h,Tame.read]
  exact (P.off y odd x miss ne _ (Tame.lift_mem _)).trans
    (Removed.old_blank _ _ (fun e => J.good i q hq (.inl e)) (J.inside i hq) (Tame.lift_mem _))

def beyond (q : Nat.Primes) : Prop :=
  q ∉ P.slots ∧ ∀ i, q ∉ (J.band i).primes

omit [Fintype G] in
theorem wild_beyond : P.beyond p :=
  ⟨fun hq => P.good _ hq (.inl rfl),fun i hq => J.good i _ hq (.inl rfl)⟩

theorem fixed_inertia {q : Nat.Primes} (hq : P.beyond q) (g : GLoc q) (hg : g ∈ inertia q) :
    P.assembled y odd x (North.loc q g) = Removed.old J.T y (North.loc q g) := by
  have miss : q ∉ Set.range (v₀) := by
    rintro ⟨i,rfl⟩
    exact hq.2 i (J.place_inside y odd _ i)
  exact P.off y odd x miss (fun e => hq.1 (e.symm ▸ (Finset.mem_filter.mp x.2.1.property).1)) g hg

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.read_in_band
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.fixed_inertia
