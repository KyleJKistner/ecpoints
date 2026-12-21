import Bridge.UnramifiedFrobenius
import Bridge.CurveInertia
import Bridge.EulerAll

/-!
# Restriction, recording fields and the single-Frobenius test

The ambient group at the coefficient prime has two dimensions more than
twice the unramified subgroup. At other good primes the recording field
is unramified precisely when the recorded classes restrict into that
subgroup. At residual identity Frobenius, the entire localization rank
on such a subspace agrees with evaluation rank.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200
namespace ECPoints.Curve
open ECPoints.Local Local.Unramified
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh Modularity.Def
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Module Selmer Primitive ContinuousFibre ResidualRows ArithDual ArithDual.Audit
open scoped Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p

open OAI.NumberTheory.RankCircuits

/-- Euler formula with the unramified subgroup in place of the fixed space. -/
theorem unramified_all (hp : 3 ≤ p.val) :
    finrank k (classesAt E p q) =
      2 * (finrank k (unramifiedAt E p q) + if q = p then 1 else 0) := by
  rw [unramified_fixed, euler_fixed E p q hp]

theorem unramified_gap (hp : 3 ≤ p.val) :
    2 * finrank k (unramifiedAt E p p) < finrank k (classesAt E p p) := by
  rw [unramified_all E p p hp]
  simp

/-- Good reduction away from the coefficient prime supplies the inertia hypothesis. -/
theorem unramified_good_frob (hne : q ≠ p) (hq : Ramification.Good E q) :
    finrank k (unramifiedAt E p q) =
      finrank k (LinearMap.ker (localRep E p q (North.frob q) - 1)) :=
  unramified_fixed_frob E p q (fun _ hi => Record.residual_unram E p q hne hq hi)

/-- Restriction of a global cocycle into the row presentation. -/
def restrictedCycle (z : Record.Cycle E p) : placeCycles (localRep E p q) (𝓝) :=
  AllPlaces.pullZ (residual E p) (localRep E p q) (North.loc q)
    (fun _ => (North.continuous_loc q).continuousAt) (fun _ => rfl) z

/-- The global-to-local map to the archive's `PlaceH1`. -/
def restrictAt : residualH1 E p →ₗ[k] classesAt E p q :=
  (archiveEquiv (localRep E p q)).symm.toLinearMap ∘ₗ
    AllPlaces.pullH (residual E p) (localRep E p q) (North.loc q)
      (fun _ => (North.continuous_loc q).continuousAt) (fun _ => rfl)

theorem restrictAt_mk (z : Record.Cycle E p) :
    restrictAt E p q ((FibreSubgroup.boundaries (residual E p) (𝓝)).mkQ z) =
      (placeBoundaries (localRep E p q) (𝓝)).mkQ (restrictedCycle E p q z) := rfl

/-- The field-support condition from `CurveInertia` on a global representative
is exactly unramifiedness in local cohomology, also for ramified coefficients. -/
theorem restrictAt_unramified (z : Record.Cycle E p) :
    restrictAt E p q ((FibreSubgroup.boundaries (residual E p) (𝓝)).mkQ z) ∈
      unramifiedAt E p q ↔ Record.UnramClass E p q z := by
  rw [restrictAt_mk,unramifiedAt, ← local_inertia_eq,
    archive_unramified _ (local_constant E p q), archive_zero]
  exact ⟨fun ⟨x,h⟩ => ⟨x,fun i hi => (h i hi).symm⟩,
    fun ⟨x,h⟩ => ⟨x,fun i hi => (h i hi).symm⟩⟩

theorem recording_unramified_iff {ι : Type*} [Fintype ι] (z : ι → Record.Cycle E p)
    (n : ℕ) [NumberField (Record.fieldOf E p (Record.level p n) z)]
    (hne : q ≠ p) (hq : Ramification.Good E q) :
    Unram (Record.fieldOf E p (Record.level p n) z) q ↔
      ∀ i, restrictAt E p q (Record.classes E p z i) ∈ unramifiedAt E p q := by
  rw [Record.level_unram_iff E p q z n hne (fun _ hi => Record.residual_unram E p q hne hq hi)]
  exact forall_congr' fun i => (restrictAt_unramified E p q (z i)).symm


variable (split : residual E p (North.loc q (North.frob q)) = 1)

/-- Evaluation descends through local principal cocycles at residual identity. -/
def evalAt : classesAt E p q →ₗ[k] Leaf p :=
  (placeBoundaries (localRep E p q) (𝓝)).liftQ
    ((LinearMap.proj (North.frob q)).comp (placeCycles (localRep E p q) (𝓝)).subtype) (by
      rintro z ⟨w,hw⟩
      change z.val (North.frob q) = 0
      rw [hw, Bar.d0, show localRep E p q (North.frob q) = 1 from split,
          Module.End.one_apply,sub_self])

theorem evalAt_mk (a : placeCycles (localRep E p q) (𝓝)) :
    evalAt E p q split ((placeBoundaries (localRep E p q) (𝓝)).mkQ a) =
      a.val (North.frob q) := rfl

theorem evalAt_restrict (x : residualH1 E p) :
    evalAt E p q split (restrictAt E p q x) =
      residualEval E p (North.loc q (North.frob q)) split x := by
  obtain ⟨z,rfl⟩ := (FibreSubgroup.boundaries (residual E p) (𝓝)).mkQ_surjective x
  rfl

/-- The zero test on unramified classes requires no condition on the action of inertia. -/
theorem evalAt_zero_iff (x : classesAt E p q) (hx : x ∈ unramifiedAt E p q) :
    evalAt E p q split x = 0 ↔ x = 0 := by
  constructor
  · obtain ⟨a,ha,rfl⟩ := (mem_unramifiedAt E p q x).mp hx
    rw [evalAt_mk,unramified_zero_iff p q (local_constant E p q) a ha]
    intro h
    exact ⟨0,fun i _ => map_zero _,by rw [map_zero, sub_zero, h]⟩
  · rintro rfl
    exact map_zero _

theorem restrictAt_zero_iff (x : residualH1 E p) (hx : restrictAt E p q x ∈ unramifiedAt E p q) :
    restrictAt E p q x = 0 ↔ residualEval E p (North.loc q (North.frob q)) split x = 0 := by
  rw [← evalAt_restrict]
  exact (evalAt_zero_iff E p q split _ hx).symm

/-- Restriction rank on a subspace of unramified classes equals the rank of
the evaluation map used in the recording argument. -/
theorem restrictAt_rank (S : Submodule k (residualH1 E p))
    (hs : ∀ x ∈ S, restrictAt E p q x ∈ unramifiedAt E p q) :
    finrank k (LinearMap.range ((restrictAt E p q).domRestrict S)) =
    finrank k (LinearMap.range
      ((residualEval E p (North.loc q (North.frob q)) split).domRestrict S)) := by
  let f := (restrictAt E p q).domRestrict S
  let g := (residualEval E p (North.loc q (North.frob q)) split).domRestrict S
  have h : LinearMap.ker f = LinearMap.ker g := by
    ext x
    exact restrictAt_zero_iff E p q split x.val (hs x.val x.property)
  exact f.quotKerEquivRange.finrank_eq.symm.trans
    ((Submodule.quotEquivOfEq _ _ h).finrank_eq.trans g.quotKerEquivRange.finrank_eq)

/-- At a good residual-identity place every value occurs on a unique
unramified local class. -/
def evalAtEquiv (hne : q ≠ p) (hq : Ramification.Good E q) :
    unramifiedAt E p q ≃ₗ[k] Leaf p :=
  LinearEquiv.ofBijective ((evalAt E p q split).domRestrict (unramifiedAt E p q)) (by
    constructor
    · intro x y e
      apply sub_eq_zero.mp
      apply Subtype.ext
      apply (evalAt_zero_iff E p q split _ (x-y).property).mp
      exact (map_sub (evalAt E p q split) x.val y.val).trans (sub_eq_zero.mpr e)
    · intro v
      let w : fixed (localRep E p q) (North.inertia q) :=
        ⟨v,(mem_fixed _).mpr fun i hi => by
          rw [show localRep E p q i = 1 from Record.residual_unram E p q hne hq hi,
            Module.End.one_apply]⟩
      obtain ⟨a,ha⟩ := evaluate_surjective (northDegree q) (local_constant E p q) w
      let y := (placeBoundaries (localRep E p q) (𝓝)).mkQ a.val
      have hy : y ∈ unramifiedAt E p q :=
        (mem_unramifiedAt E p q _).mpr ⟨a.val,vanishes a,rfl⟩
      exact ⟨⟨y,hy⟩,congrArg Subtype.val ha⟩)

#print axioms unramified_all
#print axioms unramified_gap
#print axioms unramified_good_frob
#print axioms restrictAt_unramified
#print axioms recording_unramified_iff
#print axioms evalAt_restrict
#print axioms evalAt_zero_iff
#print axioms restrictAt_zero_iff
#print axioms restrictAt_rank
#print axioms evalAtEquiv
end ECPoints.Curve
