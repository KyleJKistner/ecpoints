import MRField.Release.QACornerDifference
import MRField.Release.QACornerLocalExt
import MRField.Release.QACornerAtPlace

/-! # The geometric test at a good place for an unramified twist

On a global primary crossed cochain, the selected geometric condition
is equivalent to vanishing on inertia. The converse constructs a
boundary in the global torsion and then maps it into the local closure.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8600
namespace QACorner.Kummer
open MRField MRField.Orbit MRField.Arch MRScout MRScout.Selected MRScout.Lattice
open OAI.NumberTheory.Transcendence Arith Arith.Local
variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    {p t : ℕ} [hp : Fact p.Prime] (φ : SAV.GK K →* Indices p t) (hc : IsLocallyConstant φ)
    {r : Nat.Primes} (i : qbar →+* Qpbar r.val)
local notation "J" => number K
local notation "H" => localGal J i
local notation "τ" => localMap (k := K) i
local notation "α" => Change.model A φ hc
local notation "X" => AddCommGroup.primaryComponent (Change.fibre A p t K) p
local notation "β" => Primary.action p α
local notation "w" => completion K K i
local notation "σ" => PlaceMap.pull J i
local notation "j" => Change.embed A p t w
variable (ok : Good.sound A p r) (fro : Good.Frobenius A p r)
  (off : ∀ v : localGal (number K) i, v.val ∈ inertia r.val → φ (localMap (k := K) i v) = 1)

include ok off in
theorem inertia_fixed (v : H) (hv : v.val ∈ inertia r.val) (x : X) :
    (β).act (τ v) x = x := by
  obtain ⟨n,h⟩ := AddCommGroup.mem_primaryComponent.mp x.property
  apply Subtype.ext
  apply Subtype.ext
  funext a
  change ((α).act (τ v) x.val).val a = _
  rw [twist_apply,off v hv,inv_one,one_mul]
  exact sound_split A i ok v hv n _ (congrFun (congrArg Subtype.val h) a)

include ok fro off in
theorem good_boundary {x : SAV.GK K → X} (hx : (β).crossed x)
    (zero : ∀ v : H, v.val ∈ inertia r.val → x (τ v) = 0) :
    ∃ y : X, ∀ v, x (τ v) = (β).boundary y (τ v) := by
  obtain ⟨a,ha,hg⟩ := exists_geoFrobAt J i
  let g : H := ⟨a,ha⟩
  obtain ⟨y,hy⟩ := difference_onto A φ hc i fro g hg (x (τ g))
  refine ⟨y,local_ext i hx ((β).boundary_crossed y) ?_ g hg hy.symm⟩
  intro v hv
  rw [zero v hv,DiscreteAction.boundary,inertia_fixed A φ hc i ok off v hv,sub_self]

include ok fro off in
theorem good_iff {x : SAV.GK K → X} (hx : (β).crossed x) :
    x ∘ τ ∈ (original A φ hc (point i)).test ↔
      ∀ v : H, v.val ∈ inertia r.val → x (τ v) = 0 := by
  constructor
  · intro test v hv
    obtain ⟨n,h⟩ := AddCommGroup.mem_primaryComponent.mp (x (τ v)).property
    exact Subtype.ext (test_zero A φ hc i (Good.selected A i ok)
      (z := fun g => (x (τ g)).val) test v hv (off v hv) (n := n) h)
  intro zero
  let := scalars K K
  obtain ⟨y,eq⟩ := good_boundary A φ hc i ok fro off hx zero
  refine ⟨j y.val,fun v => ?_⟩
  refine (congrArg (fun x : X => j x.val) (eq v)).trans ?_
  have e : j ((α).boundary y.val (τ v)) = _ :=
    (congrArg (fun a => j ((α).boundary y.val a)) (completion_res K K i v).symm).trans
      (Change.map_boundary A w φ hc (σ v) y.val)
  exact e

end QACorner.Kummer
#print axioms QACorner.Kummer.inertia_fixed
#print axioms QACorner.Kummer.good_boundary
#print axioms QACorner.Kummer.good_iff
