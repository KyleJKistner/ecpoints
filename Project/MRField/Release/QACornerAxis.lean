import MRField.Release.QACornerRotation
import MRField.Release.QACornerRetwist

/-!
# One moving prime, in either orientation

The same geometric data work on both sides of the pairing. The
ramified character can be the option at zero or the option at one.
The chart is a conclusion of proper membership and finite splitting.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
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
variable (θ : SAV.GK K →* Indices p t) (ht : IsLocallyConstant θ)
local notation "P₀" => working A θ ht s q (point i)

structure Active (A : SAV.AbVar K) (i : qbar →+* Qpbar r.val) (n : ℕ)
    (on off : SAV.GK K →* Indices p t) (a : localGal (number K) i) : Prop where
  good : Good.sound A p r
  inertia : a.val ∈ Local.inertia r.val
  order : orderOf (on (localMap (k := K) i a)) = p^(t+1)
  split : ∀ g : localGal (number K) i, splitAt A p n (localMap (k := K) i g)
  trivial : ∀ g : localGal (number K) i, g.val ∈ Local.inertia r.val → off (localMap (k := K) i g) = 1

variable {A i φ θ} {n m : ℕ} {a : localGal (number K) i}

omit [Fact p.Prime] in
theorem Active.inverse (b : Active A i n θ φ a) : Active A i n θ⁻¹ φ⁻¹ a :=
  ⟨b.good,b.inertia,(orderOf_inv _).trans b.order,b.split,fun g hg =>
    (congrArg Inv.inv (b.trivial g hg)).trans inv_one⟩

omit [Fact p.Prime] in
theorem Active.lower (b : Active A i n θ φ a) (h : m ≤ n) : Active A i m θ φ a := by
  refine ⟨b.good,b.inertia,b.order,?_,b.trivial⟩
  intro g x hx
  apply b.split g
  rw [show n = n-m+m from (Nat.sub_add_cancel h).symm,pow_add,mul_smul,hx,smul_zero]

variable {ι : Type} [DecidableEq ι] {z y : ι} {I R : Finset ι}
    {C : Facets (Coeff.pi p t) z I (SAV.GK K) V}
open MRChecks.Faces
include act full sep in
theorem chart (options : C.Options τ y P₀ P)
    (set : insert y R = insert z I) (out : y ∉ R) (many : R.Nonempty)
    (which : Active A i (1+l) θ φ a ∨ Active A i (1+l) φ θ a) :
    Chart π P₀ P (C.atSite τ) y R := by
  rcases which with b|b
  · have turn := rotation A θ ht i s (Retwist.carries act θ ht) q full sep
      b.good a b.inertia b.order b.split
    have silent := inertial A φ hc i s q sep b.good b.trivial
    exact Facets.option_zero τ options set out many turn (fun x h => silent x h a b.inertia)
  · have turn := rotation A φ hc i s act q full sep b.good a b.inertia b.order b.split
    have silent := inertial A θ ht i s q sep b.good b.trivial
    exact Facets.option_one τ options set out many turn (fun x h => silent x h a b.inertia)

end QACorner.Kummer
#print axioms QACorner.Kummer.Active.inverse
#print axioms QACorner.Kummer.Active.lower
#print axioms QACorner.Kummer.chart
