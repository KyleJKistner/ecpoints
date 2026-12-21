import Bridge.ProcyclicNorth
import Bridge.NorthResidual
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Geometric points fixed by outside ramification

Unlike the action on all geometric points, this action is defined over
the restricted global quotient. If p belongs to the support and the
curve has good reduction outside, every p-division point of a point of
this subgroup also belongs to it. This supplies the actual divisible
group for the Tate tower, simultaneously at every p-power precision.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL
open Arithmetic (supQ)
open Selmer.Primitive
open Function Filter Topology

variable (E : WeierstrassCurve ℚ) (s : Set Nat.Primes)

noncomputable def unramifiedPoints : AddSubgroup (Tate.Geom E) where
  carrier := {P | ∀ g ∈ (π s).ker, Tate.act E g P = P}
  zero_mem' _ _ := map_zero _
  add_mem' {P Q} hP hQ g hg := (map_add _ P Q).trans (congrArg₂ (· + ·) (hP g hg) (hQ g hg))
  neg_mem' {P} hP g hg := (map_neg _ P).trans (congrArg Neg.neg (hP g hg))

lemma mem_unramified (P : Tate.Geom E) :
    P ∈ unramifiedPoints E s ↔ ∀ g ∈ (π s).ker, Tate.act E g P = P := Iff.rfl

lemma act_product (g h : North.GQ) (P : Tate.Geom E) :
    Tate.act E (g*h) P = Tate.act E g (Tate.act E h P) := by rw [map_mul]; rfl

lemma stable_unramified (g : North.GQ) {P : Tate.Geom E} (hP : P ∈ unramifiedPoints E s) :
    Tate.act E g P ∈ unramifiedPoints E s := by
  intro i hi
  have h : g⁻¹ * i * g ∈ (π s).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_mul,MonoidHom.mem_ker.mp hi,map_inv,mul_one,inv_mul_cancel]
  have e := congrArg (Tate.act E g) (hP _ h)
  rw [← act_product,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,act_product] at e
  exact e

noncomputable def fixedAction : North.GQ →* AddMonoid.End (unramifiedPoints E s) where
  toFun g := ((Tate.act E g).comp (unramifiedPoints E s).subtype).codRestrict _
    (fun x => stable_unramified E s g x.property)
  map_one' := AddMonoidHom.ext fun x => Subtype.ext (show Tate.act E 1 x.val = x.val from by
    rw [map_one]; rfl)
  map_mul' g h := AddMonoidHom.ext fun x => Subtype.ext
    (show Tate.act E (g*h) x.val = Tate.act E g (Tate.act E h x.val) from by rw [map_mul]; rfl)

lemma fixed_kernel : (π s).ker ≤ (fixedAction E s).ker :=
  fun g hg => MonoidHom.mem_ker.mpr (AddMonoidHom.ext fun P => Subtype.ext (P.property g hg))

section Descent
variable {D : Type*} [Monoid D] (f : North.GQ →* D) (hf : (π s).ker ≤ f.ker)

/-- Factor an action through the quotient, without local constancy of the whole action. -/
noncomputable def descendAction : GKS (supQ s) →* D :=
  (Units.coeHom D).comp ((π s).liftOfSurjective (π_surjective s)
    ⟨f.toHomUnits, fun _ h => MonoidHom.mem_ker.mpr
      (Units.ext (MonoidHom.mem_ker.mp (hf h)))⟩)

theorem descendAction_π (g : North.GQ) : descendAction s f hf (π s g) = f g := by
  simp [descendAction]

end Descent

noncomputable def geomAction : GKS (supQ s) →* AddMonoid.End (unramifiedPoints E s) :=
  descendAction s (fixedAction E s) (fixed_kernel E s)

theorem geomAction_π (g : North.GQ) : geomAction E s (π s g) = fixedAction E s g :=
  descendAction_π s _ _ _

theorem geomAction_val (g : North.GQ) (x : unramifiedPoints E s) :
    (geomAction E s (π s g) x).val = Tate.act E g x.val := by
  rw [geomAction_π]; rfl

theorem geomAction_orbit (x : unramifiedPoints E s) : LC₁ (𝓝) (fun g => geomAction E s g x) := by
  apply (cover s).continuous_descent
  intro g
  filter_upwards [Tate.orbit E x.val g] with h he
  exact Subtype.ext ((geomAction_val E s h x).trans (he.trans (geomAction_val E s g x).symm))


variable {s} [E.IsElliptic] (p : Nat.Primes) (hp : p ∈ s)
  (good : ∀ q ∉ s, Ramification.Good E q)

include hp good

private theorem local_division {q : Nat.Primes} (hq : q ∉ s)
    (j : North.GLoc q) (hj : j ∈ North.inertia q)
    (P : Tate.Geom E) (hP : p.val • P ∈ unramifiedPoints E s) :
    Tate.act E (North.loc q j) P = P := by
  obtain ⟨W,hw,hgood⟩ := good q hq
  obtain ⟨f,hf,_,hi⟩ := Reduction.reduce_both hw
  have h := (mem_unramified E s _).mp hP _
    ((π s).mem_ker.mpr (π_inertia q hq j hj))
  apply sub_eq_zero.mp
  apply hf _ p.val (fun d => hq ((Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp d) : q = p).symm ▸ hp))
  · rw [smul_sub,← map_nsmul,h,sub_self]
  · rw [map_sub]
    exact sub_eq_zero.mpr (hi j hj P)

/-- All geometric p-division points of an unramified point are unramified here. -/
theorem divide_mem {P : Tate.Geom E} (hP : p.val • P ∈ unramifiedPoints E s) :
    P ∈ unramifiedPoints E s := by
  let H := Ramification.fixer E P
  have hc : IsClosed (H : Set North.GQ) :=
    ((IsLocallyConstant.iff_eventually_eq (fun g => Tate.act E g P)).mpr
      (Tate.orbit E P)).isClosed_fiber P
  suffices h : (π s).ker ≤ H.normalCore from fun _ hi => H.normalCore_le (h hi)
  apply (ker_le_iff _ (H.normalCore_isClosed hc)).mpr
  intro q hq j hj g
  have h : p.val • Tate.act E g⁻¹ P ∈ unramifiedPoints E s := by
    rw [← map_nsmul]
    exact stable_unramified E s _ hP
  change Tate.act E (g * North.loc q j * g⁻¹) P = P
  rw [mul_assoc,act_product,act_product,local_division E p hp good hq j hj _ h,
    ← act_product,mul_inv_cancel,map_one]
  rfl


theorem divide_mem_iff (P : Tate.Geom E) :
    p.val • P ∈ unramifiedPoints E s ↔ P ∈ unramifiedPoints E s :=
  ⟨divide_mem E p hp good, fun h => (unramifiedPoints E s).nsmul_mem h _⟩

theorem divide_power_iff (n : ℕ) (P : Tate.Geom E) :
    (p.val ^ n : ℕ) • P ∈ unramifiedPoints E s ↔ P ∈ unramifiedPoints E s := by
  induction n with
  | zero => rw [pow_zero,one_smul]
  | succ n ih => rw [pow_succ',mul_smul,divide_mem_iff E p hp good,ih]

theorem torsion_mem (n : ℕ) {P : Tate.Geom E} (hP : (p.val ^ n : ℕ) • P = 0) :
    P ∈ unramifiedPoints E s :=
  (divide_power_iff E p hp good n P).mp (hP.symm ▸ (unramifiedPoints E s).zero_mem)

theorem unramified_divisible (P : unramifiedPoints E s) :
    ∃ Q : unramifiedPoints E s, p.val • Q = P := by
  obtain ⟨Q,hQ⟩ := Tate.divisible E p P.val
  have hm : p.val • Q ∈ unramifiedPoints E s := hQ.symm ▸ P.property
  exact ⟨⟨Q,divide_mem E p hp good hm⟩,Subtype.ext hQ⟩

end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.geomAction_orbit
#print axioms ECPoints.Global.NorthBridge.divide_mem
#print axioms ECPoints.Global.NorthBridge.divide_power_iff
#print axioms ECPoints.Global.NorthBridge.unramified_divisible
