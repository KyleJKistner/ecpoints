import Bridge.PowerReplacementSilentInertia

/-!
# The conductor cutoff for a replacement cell

The retained wild cost times the retained tame modulus, multiplied
by the selected primes and the one silent prime, suffices. In
particular one need not raise any slot prime to the full inertia order.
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
variable [Fintype G] {a : ℕ} {Y : ℝ}
  (T : PrimeSet) (y : Tame.Coordinates p a G Y)

theorem divisor_pos : 0 < divisor T y :=
  Nat.mul_pos (Tame.cost_pos _) (Tame.sample_pos _)

theorem old_kernel {N : ℕ} (hd : divisor T y ∣ N) :
    (cyclotomicSubfield N).fixingSubgroup ≤ (old T y).ker := by
  intro g hg
  let z := Tame.reduced T y
  have h₁ : Tame.cost y.1 ∣ N := (dvd_mul_right _ z.1.val).trans hd
  have h₂ : z.1.val ∣ N := (dvd_mul_left _ (Tame.cost y.1)).trans hd
  have hw : Tame.wild y.1 g = 1 := Tame.wild_kernel y.1 h₁ hg
  rw [MonoidHom.mem_ker,old,MonoidHom.mul_apply,hw,one_mul,Tame.assemble,MonoidHom.finsetProd_apply]
  refine Finset.prod_eq_one fun q _ => ?_
  rw [Tame.single,MonoidHom.comp_apply,CyclFix.prime (Tame.prime q)
    ((Nat.dvd_of_mem_primeFactors q.property).trans h₂) hg,map_one]

end Removed

namespace ConductorBands
variable {J : ConductorBands E m ℓ}
namespace SilentBand
variable (P : J.SilentBand) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)
variable (x : P.Draw y odd)

def charge := (J.model y odd).A.completed (Removed.divisor J.T y) x.1.1 * x.2.1.val.val

theorem charge_pos : 0 < P.charge y odd x :=
  Nat.mul_pos (Nat.mul_pos (Removed.divisor_pos _ _)
    (Finset.prod_pos fun i _ => (x.1.1 i).val.property.pos)) x.2.1.val.property.pos

theorem slot_dvd (i : Fin m) : (x.1.1 i).val.val ∣ P.charge y odd x :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun i => (x.1.1 i).val.val) (Finset.mem_univ i)) _) _

theorem admits : Tame.Admits (P.assembled y odd x) (P.charge y odd x) := by
  refine ⟨P.charge_pos y odd x,?_⟩
  intro g hg
  have hd : Removed.divisor J.T y ∣ P.charge y odd x :=
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have ho : Removed.old J.T y g = 1 := Removed.old_kernel _ _ hd hg
  have hp : P.pivot x.2 g = 1 := by
    rw [pivot,Orientation.factor,MonoidHom.comp_apply,
      CyclFix.prime x.2.1.val (dvd_mul_left _ _) hg,map_one]
  rw [MonoidHom.mem_ker,assembled,MonoidHom.mul_apply,hp,mul_one,
    ArrayData.MarkLift.assemble,MonoidHom.mul_apply,ho,one_mul,MonoidHom.finsetProd_apply]
  refine Finset.prod_eq_one fun i _ => ?_
  have eq : North.cycl₁ ((J.lift y odd).place ∅ (P.full y odd x) i) g = 1 :=
    CyclFix.prime _ (P.slot_dvd y odd x i) hg
  rw [ArrayData.MarkLift.factor,Orientation.factor,MonoidHom.comp_apply,eq,map_one]

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Removed.old_kernel
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.admits
