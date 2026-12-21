import Bridge.PowerReplacementSilentBand

/-!
# Inertia of simultaneous replacements

The full characters are compared on inertia before projection. At the
chosen primes their values come from precisely one factor. At all other
primes the retained character supplies the full inertial restriction.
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

namespace Removed
variable {G : Type} [CommGroup G] [Fintype G] {a : ℕ} {Y : ℝ}
  (T : PrimeSet) (y : Tame.Coordinates p a G Y)

theorem old_blank {q : Nat.Primes} (hq : q ≠ p) (ht : q ∈ T)
    {g : GLoc q} (hg : g ∈ inertia q) : old T y (North.loc q g) = 1 := by
  have e : q.val ∉ (Tame.reduced T y).1.val.primeFactors := fun h =>
    PowerLocal.Split.outside _ ((PowerLocal.Split.mem_support _ _).mpr h)
      (Finset.mem_union_right _ ht)
  rw [old,MonoidHom.mul_apply,Tame.wild_away y.1 q hq.symm g hg,
    Tame.assemble_off (Tame.reduced T y) e hg,one_mul]

theorem old_wild (g : GLoc p) (hg : g ∈ inertia p) :
    old T y (North.loc p g) = Tame.wild y.1 (North.loc p g) := by
  have h : p.val ∉ (Tame.reduced T y).1.val.primeFactors := by
    intro hp
    exact PowerLocal.Split.outside _ ((PowerLocal.Split.mem_support _ _).mpr hp)
      (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  rw [old,MonoidHom.mul_apply,Tame.assemble_off _ h hg,mul_one]

theorem old_read {q : Nat.Primes} (hq : q ≠ p) (ht : q ∉ T) :
    Tame.read (old T y) q = PowerLocal.Split.value y.2 q := by
  apply Eq.trans _ (PowerLocal.Split.value_keep T y.2 ht)
  change Tame.read (old T y) q = PowerLocal.Split.value (Tame.reduced T y) q
  rw [← read_single,Tame.read,Tame.read,old,MonoidHom.mul_apply,
    Tame.wild_away y.1 q hq.symm _ (Tame.lift_mem q),one_mul]

end Removed

namespace ConductorBands
variable {J : ConductorBands E m ℓ}
namespace SilentBand
variable (P : J.SilentBand) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)
variable (x : P.Draw y odd)
local notation "A₀" => RankStratum.A (J.model y odd)
local notation "R₀" => J.lift y odd
local notation "D₀" => Orientation.conductor
local notation "q₀" => Subtype.val (Prod.fst (Prod.snd x))
local notation "v₀" => ArrayData.place (A₀) (P.core y odd x)

theorem place_ne (i : Fin m) : v₀ i ≠ p :=
  fun e => J.good i _ (J.place_inside y odd _ i) (.inl e)

theorem pivot_ne : q₀ ≠ p := fun e => P.good_at x.2 (.inl e)

theorem pivot_out : q₀ ∉ Set.range v₀ :=
  fun ⟨i,e⟩ => P.disjoint x.2 y odd _ i e.symm

theorem at_slot (i : Fin m) (g : GLoc (v₀ i)) (hg : g ∈ inertia (v₀ i)) :
    P.assembled y odd x (North.loc (v₀ i) g) =
      (R₀).factor D₀ ∅ (P.full y odd x) i (North.loc (v₀ i) g) := by
  have hz : P.pivot x.2 (North.loc (v₀ i) g) = 1 :=
    Orientation.conductor.away _ _ (P.divides x.2) _ (fun e => P.disjoint x.2 y odd _ i (Eq.symm e)) g hg
  rw [assembled,MonoidHom.mul_apply,hz,mul_one]
  exact (R₀).inertia_full D₀ ∅ (P.full y odd x) i
    (fun _ h => Removed.old_blank _ _ (P.place_ne y odd x i) (J.place_deleted y odd _ i) h) g hg

theorem at_pivot (g : GLoc q₀) (hg : g ∈ inertia q₀) :
    P.assembled y odd x (North.loc q₀ g) = P.pivot x.2 (North.loc q₀ g) := by
  rw [assembled,MonoidHom.mul_apply,
    (R₀).inertia_remaining D₀ ∅ (P.full y odd x) _ _ (P.pivot_out y odd x) g hg,
    Removed.old_blank _ _ (P.pivot_ne y odd x) (P.inside_at x.2) hg,one_mul]

theorem off {q : Nat.Primes} (miss : q ∉ Set.range v₀) (ne : q ≠ q₀)
    (g : GLoc q) (hg : g ∈ inertia q) :
    P.assembled y odd x (North.loc q g) = Removed.old J.T y (North.loc q g) := by
  have hz : P.pivot x.2 (North.loc q g) = 1 := Orientation.conductor.away _ _ (P.divides x.2) _ ne g hg
  rw [assembled,MonoidHom.mul_apply,hz,mul_one]
  exact (R₀).inertia_remaining D₀ ∅ (P.full y odd x) _ _ miss g hg

theorem slot_read (i : Fin m) :
    Tame.read (P.assembled y odd x) (v₀ i) = (x.1.2 i).val :=
  (P.at_slot y odd x i _ (Tame.lift_mem _)).trans ((R₀).factor_read ∅ (P.full y odd x) i)

theorem silent_read :
    Tame.read (P.assembled y odd x) q₀ = x.2.2.val :=
  (P.at_pivot y odd x _ (Tame.lift_mem _)).trans (P.pivot_read x.2)

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.at_slot
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.at_pivot
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.off
