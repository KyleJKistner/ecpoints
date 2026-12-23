import MRField.Release.QACornerProjected
import MRField.Release.QACornerGeometry
import MRField.Release.QACornerCalm

/-!
# The inertia graph on the actual working submodule

All cochains in the selected condition obey the graph for the same
unit. The selected point action need only be split through depth
one plus the cost of the scale. Away from the retained places only
the inertia part of that splitting is needed.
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

def rotation (ok : Good.sound A p r) (g : H) (hg : g.val ∈ inertia r.val)
    (ord : orderOf (φ (τ g)) = p^(t+1)) (fix : ∀ a : H, splitAt A p (1+l) (τ a)) :
    Rotation π g P where
  act a := q.motion B full sep (τ a)
  d := (generator_slope A φ hc i s act q full sep g ok hg ord).choose
  inertia := (generator_slope A φ hc i s act q full sep g ok hg ord).choose_spec
  split a := q.first_split B full sep (τ a) (residual_fixed A φ hc s act _ (fix a))
  crossed _ h := working_crossed A φ hc i s act q full sep h
  quiet _ h := quiet A φ hc i s q sep ok g hg h

open Finset
variable {ι : Type} [DecidableEq ι] {z : ι} {I : Finset ι}
    {C : Facets (Coeff.pi p t) z I (SAV.GK K) V}

theorem outside_split (ok : Good.sound A p r)
    (off : ∀ g : H, g.val ∈ inertia r.val → ∀ a ∈ I, C.digit (residue p t) (τ g) a = 0) :
    Projection.Split i C B := fun g hg =>
  ⟨off g hg,residual_fixed A φ hc s act _ (sound_split A i ok g hg (1+l))⟩

theorem unused (ok : Good.sound A p r)
    (off : ∀ g : H, g.val ∈ inertia r.val → φ (τ g) = 1) (fixed : C.fixed τ P)
    (separated : q.Separates) : Projection.Unused i C P :=
  ⟨fixed,inertial A φ hc i s q separated ok off⟩

end QACorner.Kummer
#print axioms QACorner.Kummer.rotation
#print axioms QACorner.Kummer.outside_split
#print axioms QACorner.Kummer.unused
