import Bridge.PowerReplacementMarkedExt

/-!
# Removing the varying tame bands at the conductor level

Retain the actual wild choice, and drop precisely the designated tame
positions. The old character has no ramification in those bands. Its
support divisor keeps the true wild cost, which may be one.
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
namespace Removed
variable {G : Type} [CommGroup G] [Fintype G] {a : ℕ} {X : ℝ}
  (ℓ : G →* Sampling.Cyclic p (d+1)) (T : PrimeSet) (y : Tame.Coordinates p a G X)

def old : GQ →* G := Tame.wild y.1 * Tame.assemble (Tame.reduced T y)

def baseline := ℓ.comp (old T y)

def divisor := Tame.cost y.1 * (Tame.reduced T y).1.val

theorem lc : IsLocallyConstant (baseline ℓ T y) :=
  ((Tame.wild_lc y.1).mul (Tame.assemble_lc (Tame.reduced T y))).comp ℓ

theorem off {q : Nat.Primes} (hq : q ≠ p)
    (hv : q ∉ PowerLocal.Split.support (Tame.reduced T y)) {g : GLoc q} (hg : g ∈ inertia q) :
    baseline ℓ T y (North.loc q g) = 1 := by
  have e := mt (PowerLocal.Split.mem_support _ q).mpr hv
  rw [baseline,MonoidHom.comp_apply,old,MonoidHom.mul_apply,Tame.wild_away y.1 q hq.symm g hg,
    Tame.assemble_off (Tame.reduced T y) e hg,one_mul,map_one]

theorem blank {q : Nat.Primes} (hq : q ≠ p) (ht : q ∈ T)
    {g : GLoc q} (hg : g ∈ inertia q) : baseline ℓ T y (North.loc q g) = 1 :=
  off ℓ T y hq (fun hs => PowerLocal.Split.outside _ hs (Finset.mem_union_right _ ht)) hg

theorem unramified {q : Nat.Primes} (hq : q ≠ p) (ht : q ∈ T) :
    ¬ramified q (baseline ℓ T y) :=
  fun ⟨_,hg,h⟩ => h (blank ℓ T y hq ht hg)

theorem wild (g : GLoc p) (hg : g ∈ inertia p) :
    baseline ℓ T y (North.loc p g) = ℓ (Tame.wild y.1 (North.loc p g)) := by
  have h : p.val ∉ (Tame.reduced T y).1.val.primeFactors := by
    intro hp
    exact PowerLocal.Split.outside _ ((PowerLocal.Split.mem_support _ _).mpr hp)
      (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  rw [baseline,MonoidHom.comp_apply,old,MonoidHom.mul_apply,Tame.assemble_off _ h hg,mul_one]

theorem read_single {U : PrimeSet} {Y : ℝ} (x : Tame.Sample G U Y) (v : Nat.Primes) :
    Tame.read (Tame.assemble x) v = PowerLocal.Split.value x v := by
  by_cases hv : v.val ∈ x.1.val.primeFactors
  · exact (Tame.assemble_read x ⟨v.val,hv⟩).trans
      (PowerLocal.Split.value_factor x ⟨v.val,hv⟩).symm
  · rw [PowerLocal.Split.value,dite_eq_right hv]
    exact Tame.assemble_off x hv (Tame.lift_mem _)

theorem read {v : Nat.Primes} (hv : v ≠ p) :
    Tame.read (baseline ℓ T y) v = ℓ (PowerLocal.Split.value (Tame.reduced T y) v) := by
  rw [← read_single,Tame.read,Tame.read,baseline,MonoidHom.comp_apply,old,MonoidHom.mul_apply,
    Tame.wild_away y.1 v hv.symm _ (Tame.lift_mem v),one_mul]

theorem original {v : Nat.Primes} (hv : v ≠ p) (ht : v ∉ T) :
    Tame.read (baseline ℓ T y) v = ℓ (PowerLocal.Split.value y.2 v) :=
  (read ℓ T y hv).trans (congrArg ℓ (PowerLocal.Split.value_keep T y.2 ht))

theorem ram (v : Nat.Primes) (hr : ramified v (baseline ℓ T y)) : v.val ∣ divisor T y := by
  obtain ⟨g,hg,ne⟩ := hr
  by_cases hv : v = p
  · subst v
    apply dvd_mul_of_dvd_left
    by_contra hn
    have hk := Tame.wild_kernel (w := y.1) (dvd_refl (Tame.cost y.1))
    rw [← ker_cyclModMap_eq_fixingSubgroup (Tame.cost_pos _)] at hk
    have hm : p.val ∉ (Tame.cost y.1).primeFactors := fun h => hn (Nat.dvd_of_mem_primeFactors h)
    have e := MonoidHom.mem_ker.mp (hk (MonoidHom.mem_ker.mpr
      (cyclModMap_loc_inertia_eq_one_of_not_mem _ hm hg)))
    apply ne
    rw [MonoidHom.comp_apply,wild ℓ T y g hg,e,map_one]
  · have hs : v ∈ PowerLocal.Split.support (Tame.reduced T y) :=
      by_contra fun h => ne (off ℓ T y hv h hg)
    exact dvd_mul_of_dvd_right
      (Nat.dvd_of_mem_primeFactors ((PowerLocal.Split.mem_support _ _).mp hs)) _

end Removed
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Removed.unramified
#print axioms ECPoints.PowerLocal.Replacement.Removed.wild
#print axioms ECPoints.PowerLocal.Replacement.Removed.original
#print axioms ECPoints.PowerLocal.Replacement.Removed.ram
