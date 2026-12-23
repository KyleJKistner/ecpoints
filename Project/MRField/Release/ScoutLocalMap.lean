import MRField.Release.ScoutAdic
import OAI.NumberTheory.ShaAV.Statement.Finiteness
import OAI.NumberTheory.Transcendence.Arith.CFT.Kummer

/-!
# Restrict a p-adic decomposition group to the geometers' completion

There is no choice of a common algebraic closure in the two libraries.
A map on algebraic closures, continuous restriction and the action
identity suffice to carry local primitives from one to the other.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 5600
namespace MRScout.PlaceMap
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT.Kummer
open Function Filter Topology
variable (J : IntermediateField ℚ ℂ) [NumberField J] {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : qbar →+* Qpbar ℓ)

def place : SAV.Place J := SAV.Place.finite (finPlace J ι)
local notation "E" => SAV.Place.Completion (place J ι)
local notation "L" => Qpbar ℓ
local notation "H" => localGal J ι

def base : E →+* L := (localMap J ι).comp (Adic.atFinite (finPlace J ι))

theorem base_spec (x : J) : base J ι (algebraMap J E x) = ι (inclQbar J x) := by
  change localMap J ι (Adic.atFinite (finPlace J ι) (algebraMap J _ x)) = _
  rw [Adic.agree,localMap_algebra]

theorem fixed (g : H) (x : E) : g.val (base J ι x) = base J ι x :=
  fix_localMap ι _ g.property

theorem extend : ∃ t : AlgebraicClosure E →+* L, ∀ x,
    t (algebraMap E (AlgebraicClosure E) x) = base J ι x := by
  let := (base J ι).toAlgebra
  let t : AlgebraicClosure E →ₐ[E] L := IsAlgClosed.lift
  exact ⟨t.toRingHom,t.commutes⟩

def top := (extend J ι).choose

theorem top_spec (x : E) :
    top J ι (algebraMap E (AlgebraicClosure E) x) = base J ι x :=
  (extend J ι).choose_spec x

theorem move (g : H) :
    ∃ σ : SAV.GK E, ∀ x, top J ι (σ x) = g.val (top J ι x) := by
  let := (base J ι).toAlgebra
  let t : AlgebraicClosure E →ₐ[E] L :=
    { (top J ι) with commutes' := top_spec J ι }
  let w : AlgebraicClosure E →ₐ[E] L :=
    { g.val.toRingEquiv.toRingHom.comp (top J ι) with
      commutes' := fun x => (congrArg g.val (top_spec J ι x)).trans (fixed J ι g x) }
  exact SAV.embeddings_differ t w (fun x => (t.commutes x).trans (w.commutes x).symm)

def pull : H →* SAV.GK E :=
  MonoidHom.mk' (fun g => (move J ι g).choose) (by
    intro g h
    ext x
    apply (top J ι).injective
    rw [AlgEquiv.mul_apply,(move J ι _).choose_spec,(move J ι _).choose_spec,
      (move J ι _).choose_spec]
    rfl)

theorem pull_spec (g : H) (x : AlgebraicClosure E) :
    top J ι (pull J ι g x) = g.val (top J ι x) :=
  (move J ι g).choose_spec x

theorem continuous : Continuous (pull J ι) := by
  apply continuous_krull_iff.mpr
  intro x _ g
  filter_upwards [(continuous_subtype_val.tendsto g).eventually
    (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (top J ι x)) g.val)] with h e
  apply (top J ι).injective
  rw [pull_spec,pull_spec]
  exact e

end MRScout.PlaceMap
#print axioms MRScout.PlaceMap.pull_spec
#print axioms MRScout.PlaceMap.continuous
