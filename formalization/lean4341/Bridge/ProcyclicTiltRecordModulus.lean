import Bridge.ProcyclicTiltRecordPanel
import Bridge.ProcyclicTiltRecordDivisibility

/-!
# Every prior character actually factors through the full draw's cyclotomic modulus
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000

variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ} (φ : ↥(MarkedSpace G X))

local notation "Q₂" => Site.selected p d π E S hp hG φ
local notation "J₂" => activeSites E p S hp hG d π φ
local notation "w₂" => Pivot.degree p d π ∘ inertiaType φ.val

local notation "L₂" => slots p d π E S hp hG hb φ

local notation "A₂" => arrange p d π E S hp hG hb φ

local notation "B₂" => retained p d π E S hp hG φ

local notation "K₂" => readKey p d π E S hp hG hb

local notation "N₂" => kwConductor (fixedField φ.val)

theorem slot_divisor (i : Fin (Q₂).card) : ((A₂).place i).val ∣ (N₂) :=
  project_divisor p hp hG φ.val π
    ((A₂).selected_active (selection p d π E S hp hG hb φ) i).2.1

theorem known_admits (J : Finset (Fin (Q₂).card)) :
    Admits ((A₂).portion J) (N₂) := by
  obtain ⟨pos,ker⟩ := marked_modulus p hp hG φ.val
  refine ⟨pos,?_⟩
  intro g hg
  have one (i : Fin (Q₂).card) : (A₂).factor i g = 1 := by
    change π ((L₂).part hG φ.val i g) = 1
    have dpr : ((L₂).prime i).val ∣ (N₂) := slot_divisor p d π E S hp hG hb φ i
    rw [Slots.part,Replacement.Orientation.factor,MonoidHom.comp_apply,
      CyclFix.prime _ dpr hg,map_one,map_one]
  have seed : (A₂).seed g = 1 := by
    have h := DFunLike.congr_fun (A₂).total g
    simp only [MonoidHom.mul_apply,MonoidHom.finsetProd_apply,one,prod_const_one,mul_one] at h
    rw [← h,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (ker hg),map_one]
  rw [MonoidHom.mem_ker,Schedule.portion,MonoidHom.mul_apply,seed,one_mul,
    MonoidHom.finsetProd_apply]
  exact prod_eq_one (fun i _ => one i)

variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)

local notation "D₂" => block p d π E S hp hG hb (X := X)

local notation "R₂" => panel p d π E S hp hG hb (X := X)

local notation "H₂" => (R₂) K

theorem prior_admits (x : ↥((D₂) K)) (i : Fin K.m) :
    Admits (((H₂).schedule x).prior i) (kwConductor (fixedField x.val.val)) := by
  obtain ⟨u,hu⟩ := x
  have e : (K₂) u = K := (mem_filter.mp hu).2
  subst K
  exact known_admits p d π E S hp hG hb u (univ.filter (fun j => j < i))

theorem prior_divides (x : ↥((D₂) K)) (i : Fin K.m) :
    kwConductor (IntermediateField.fixedField (((H₂).schedule x).prior i).ker) ∣
      kwConductor (fixedField x.val.val) :=
  conductor_dvd p hp (IsPGroup.of_card (Sampling.cyclic_card p (d+1))) _
    (((H₂).schedule x).prior_lc i) (prior_admits p d π E S hp hG hb K x i)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.slot_divisor
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.known_admits
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.prior_admits
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.prior_divides
