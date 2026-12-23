import MRField.Release.QACornerAtPlace
import MRField.Release.QACornerScaled
import MRField.Release.QACornerIntegral
import MRField.Release.QACornerMarks

/-!
# Crossed laws and inertia for the selected working conditions

Take finite witnesses separately for each digit. Separation on the
working lattice makes their conclusions into integral equalities.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3750000
set_option maxRecDepth 9100
namespace QACorner.Kummer
open MRField MRField.Orbit MRField.Arch MRScout MRScout.Selected MRScout.Lattice
open OAI.NumberTheory.Transcendence Arith Arith.Local
variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    {p t : ℕ} [hp : Fact p.Prime] (φ : SAV.GK K →* Indices p t) (hc : IsLocallyConstant φ)
    {r : Nat.Primes} (i : qbar →+* Qpbar r.val)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N} {l : ℕ}
    {β : DiscreteAction (SAV.GK K) N}
    (s : Scale (Primary.operator p (Change.D A p t K)) E l)
    (act : Carries s (Primary.action p (Change.model A φ hc)) β)
    {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    (q : Readings (Coeff.pi p t) V E) (full : q.Complete) (sep : q.Separates)
local notation "J" => number K
local notation "H" => localGal J i
local notation "τ" => localMap (k := K) i
local notation "α" => Change.model A φ hc
local notation "D" => Change.D A p t K
local notation "X" => AddCommGroup.primaryComponent (Change.fibre A p t K) p
local notation "ram" => ramified p t (pointAction A K) φ hc
local notation "op" => Primary.operator p D
local notation "L" => Primary.stable p (Ramified.stable ram)
local notation "B" => Carries.stable act L
local notation "π" => Coeff.pi p t
local notation "P" => working A φ hc s q (point i)
local notation "j" => AddSubgroup.subtype X
include act in
theorem projected_crossed {x : H → N} (h : x ∈ (projected A φ hc s (point i)).test)
    (g u : H) : x (g*u) = x g + β.act (τ g) (x u) := by
  obtain ⟨_,z,hz,_,eq⟩ := ((rule A φ hc (point i)).primary_image ram s.out s.forward).mp h
  have law : z (g*u) = z g + (Primary.action p α).act (τ g) (z u) :=
    Subtype.ext (test_crossed A φ hc i hz g u)
  exact (eq (g*u)).symm.trans ((congrArg s.out law).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) (eq g)
      ((act.out (τ g) (z u)).trans (congrArg (β.act (τ g)) (eq u))))))

theorem projected_zero (ok : Good.localGood A i p)
    {x : H → N} (h : x ∈ (projected A φ hc s (point i)).test)
    (g : H) (hg : g.val ∈ inertia r.val) (off : φ (τ g) = 1) : x g = 0 := by
  obtain ⟨n,z,hz,k,eq⟩ := ((rule A φ hc (point i)).primary_image ram s.out s.forward).mp h
  have zero : z g = 0 :=
    Subtype.ext (test_zero A φ hc i ok hz g hg off (n := n)
      ((ram).killed ((Primary.killed p).mp (k g))))
  exact (eq g).symm.trans ((congrArg s.out zero).trans (map_zero _))

theorem working_crossed {x : H → V} (h : x ∈ P) (g u : H) :
    x (g*u) = x g + q.motion B full sep (τ g) (x u) := by
  apply sep
  intro n
  rw [map_add,q.move]
  exact projected_crossed A φ hc i s act (h n) g u

include sep in
theorem working_zero (ok : Good.localGood A i p) {x : H → V} (h : x ∈ P)
    (g : H) (hg : g.val ∈ inertia r.val) (off : φ (τ g) = 1) : x g = 0 := by
  apply sep
  intro n
  rw [map_zero]
  exact projected_zero A φ hc i s ok (h n) g hg off

include sep in
theorem inertial (ok : Good.sound A p r) (off : ∀ g : H, g.val ∈ inertia r.val → φ (τ g) = 1) :
    Projection.Inertial i P :=
  fun _ h g hg => working_zero A φ hc i s q sep (Good.selected A i ok) h g hg (off g hg)

include sep in
theorem quiet (ok : Good.sound A p r) (a : H) (ha : a.val ∈ inertia r.val)
    {x : H → V} (hx : x ∈ P) (g : H) : x ((a*g)⁻¹*(g*a)) = 0 := by
  apply working_zero A φ hc i s q sep (Good.selected A i ok) hx
  · change (a.val * g.val)⁻¹ * (g.val * a.val) ∈ inertia r.val
    rw [mul_inv_rev,← mul_assoc]
    exact (inertia r.val).mul_mem
      (Subgroup.Normal.conj_mem' (inferInstance : (inertia r.val).Normal)
        _ ((inertia r.val).inv_mem ha) _) ha
  · simp only [map_mul,map_inv]
    rw [mul_comm (φ (τ a)),inv_mul_cancel]

end QACorner.Kummer
#print axioms QACorner.Kummer.projected_crossed
#print axioms QACorner.Kummer.projected_zero
#print axioms QACorner.Kummer.working_crossed
#print axioms QACorner.Kummer.working_zero
#print axioms QACorner.Kummer.inertial
#print axioms QACorner.Kummer.quiet
