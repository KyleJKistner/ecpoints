import Bridge.PowerReplacementConductorFibre

/-!
# One separate silent band in a conductor stratum

The selected width-two marks and this width-zero mark all vary.
Each selected generator and every pivot generator is retained at
its full order in G. Only its image enters the projected profile.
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

structure SilentBand (J : ConductorBands E m ℓ) where
  slots : PrimeSet
  sub : Subgroup G
  h : ℕ
  info : InertiaType ℓ sub h d
  inside : slots ⊆ J.T
  good : ∀ q ∈ slots, ¬ bad E p q
  separate : ∀ i, Disjoint slots (J.band i).primes

namespace SilentBand
variable (P : J.SilentBand)

def primes := P.slots.filter fun q => width E p q = 0 ∧ Nat.card P.sub ∣ q.val-1

abbrev Pair := ↥P.primes × Generator P.sub

variable (u : P.Pair)

theorem good_at : ¬ bad E p u.1.val := P.good _ (Finset.mem_filter.mp u.1.property).1

theorem width_zero : width E p u.1.val = 0 := (Finset.mem_filter.mp u.1.property).2.1

theorem inside_at : u.1.val ∈ J.T := P.inside (Finset.mem_filter.mp u.1.property).1

theorem divides : orderOf u.2.val ∣ u.1.val.val-1 := by
  rw [← Nat.card_zpowers,u.2.property]
  exact (Finset.mem_filter.mp u.1.property).2.2

theorem full_order : orderOf (ℓ u.2.val) = p.val^(d+1) := P.info.projected_order u.2

def pivot := Orientation.conductor.factor u.1.val u.2.val (P.divides u)

theorem pivot_lc : IsLocallyConstant (P.pivot u) := Orientation.conductor.factor_lc _ _ _

theorem pivot_read : Tame.read (P.pivot u) u.1.val = u.2.val := Orientation.read_factor _ _ _

theorem pivot_nontrivial : u.2.val ≠ 1 := by
  intro e
  exact P.info.C_ne (by rw [← u.2.property,e]; simp)

variable [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)

abbrev Positions := (J.model y odd).A.PrimeRow × (J.lift y odd).Marks

abbrev Draw := Positions (J := J) y odd × P.Pair

theorem disjoint (c : (J.model y odd).A.Core) (i : Fin m) :
    u.1.val ≠ (J.model y odd).A.place c i := by
  intro h
  have eq := P.width_zero u
  rw [h,J.place_wide y odd c i] at eq
  exact (by decide : (2:ℕ) ≠ 0) eq


variable (x : P.Draw y odd)

def full : (J.lift y odd).Full ∅ := (⟨x.1.1,1⟩,x.1.2)

def core : (J.model y odd).A.Core := ((J.lift y odd).down ∅ (P.full y odd x)).1

def assembled : GQ →* G :=
  (J.lift y odd).assemble Orientation.conductor ∅ (P.full y odd x) (Removed.old J.T y) *
    P.pivot x.2

theorem assembled_lc : IsLocallyConstant (P.assembled y odd x) :=
  (((Tame.wild_lc _).mul (Tame.assemble_lc _)).mul
    (Patching.product_lc _ (fun _ => Orientation.conductor.factor_lc _ _ _) _)).mul (P.pivot_lc x.2)

theorem projected :
    ℓ.comp (P.assembled y odd x) =
      ((J.model y odd).A.skeleton Orientation.conductor (P.core y odd x)).seed *
        ℓ.comp (P.pivot x.2) := by
  have he := (J.lift y odd).project_assemble Orientation.conductor ∅ (P.full y odd x)
    (β := Removed.old J.T y) rfl
  rw [core,← he]
  apply MonoidHom.ext
  intro g
  simp only [assembled,MonoidHom.comp_apply,MonoidHom.mul_apply,map_mul]

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.pivot_read
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.assembled_lc
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.projected
