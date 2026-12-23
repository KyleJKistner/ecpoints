import MRField.Release.QACornerLengths
import MRField.Release.QACornerSelmer
import MRField.Release.QACornerPrimary
import MRField.Release.QACornerTransfer
import MRField.Release.ScoutLatMatch
import MRField.SelmerFacts

/-!
# The parameter on the primary Selmer cochains has the host lengths

The inclusion into the global cochain subgroup sees all the parameter
kernels, by the bounded test equivalence. No statement about arbitrary
points of infinite order is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7900
namespace QACorner.Kummer
open MRField MRField.Arch MRField.Orbit MRField.LiftGap MRScout.Lattice SAV
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    (A : AbVar k) {p t : ℕ} [Fact p.Prime]
    (φ : GK K →* Indices p t) (hc : IsLocallyConstant φ)
    (a b : Point)

abbrev site (K : Type) [Field K] [NumberField K] (a b : Point) :=
  ↥(Point.places K a b)
abbrev maps (i : site K a b) : Point.group K i.val → GK K := Point.map K i.val

local notation "M" => Change.fibre A p t K
local notation "D" => Change.D A p t K
local notation "α" => Change.model A φ hc
local notation "ram" => ramified p t (pointAction A K) φ hc
local notation "X" => AddCommGroup.primaryComponent M p
local notation "j" => AddSubgroup.subtype X
local notation "op" => Primary.operator p D
local notation "β" => Primary.action p α

abbrev original (i : Point) := (rule A φ hc i).primary ram

abbrev ambient :=
  LocalRule.allowed β (maps (K := K) a b) (fun i => original A φ hc i.val)

abbrev operator : AddMonoid.End (ambient A φ hc a b) :=
  LocalRule.parameter β (maps (K := K) a b) (fun i => original A φ hc i.val)
    (Primary.stable p (Ramified.stable ram))

def toHost (odd : 2 < p) : ambient A φ hc a b →+ Change.allowed A φ hc where
  toFun x := ⟨j ∘ x.val,by
    obtain ⟨n,kx⟩ := bounded x.property.1.1 (Primary.exhausts ram)
    exact (allowed_iff A φ hc a b odd (x := j ∘ x.val) (n := n)
      (fun g => (Primary.killed p).mp (kx g))).mpr
      ⟨crossed_map j («α» := β) («β» := α) (fun _ _ => rfl) x.property.1,
        fun i hi => x.property.2 ⟨i,hi⟩⟩⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

theorem full (odd : 2 < p) (n : ℕ) (x : Change.allowed A φ hc)
    (h : (Change.parameter A φ hc ^ n) x = 0) :
    ∃ y, toHost A φ hc a b odd y = x := by
  have kx (g) : (D^n) (x.val g) = 0 := by
    rw [← Change.parameter_value A φ hc,h]
    rfl
  let y : GK K → X := fun g => ⟨x.val g,AddCommGroup.mem_primaryComponent.mpr
    ⟨n,(ram).killed (kx g)⟩⟩
  have ly : IsLocallyConstant y := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp x.property.1.1 g] with u hu
    exact Subtype.ext hu
  exact ⟨⟨y,⟨ly,fun g u => Subtype.ext (x.property.1.2 g u)⟩,
    fun i => of_allowed A φ hc i.val x.property⟩,rfl⟩

def matchHost (odd : 2 < p) :
    KernelMatch (Change.parameter A φ hc) (operator A φ hc a b) where
  «j» := toHost A φ hc a b odd
  inj _ _ h := Subtype.ext (funext fun g => Subtype.ext (congrFun (congrArg Subtype.val h) g))
  comm _ := Subtype.ext rfl
  full := full A φ hc a b odd

end QACorner.Kummer
#print axioms QACorner.Kummer.toHost
#print axioms QACorner.Kummer.full
#print axioms QACorner.Kummer.matchHost
