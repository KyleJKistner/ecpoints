import Selmer.RowsGlobal
import Selmer.FibreSubgroup

/-!
# Residual global Selmer classes inside ordinary global H¹

The residual row construction imposes local conditions on cocycles before
dividing by principal cochains. The specialization construction imposes
them on cohomology classes. Over a field these descriptions agree on the
same diagram, with the very same global representatives and basis columns.
No injectivity of the local positive maps is needed for this identification.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualSelmerEquiv
open Filter Bar Boundary ContinuousFibre ResidualRows FibreSubgroup

variable {k W Γ S ι : Type*} [Field k] [AddCommGroup W] [Module k W] [Group Γ]
  {L : Γ →* Module.End k W} {N : Γ → Filter Γ}

/-- The row construction's local cochain test is the preimage of the
positive cohomological image on continuous local cocycles. -/
theorem localImage_iff (P : Positive L N) (x : cycles L N) :
    x.val ∈ localImage P ↔ (boundaries L N).mkQ x ∈ LinearMap.range (positiveMap P) := by
  rw [mem_positiveImage]
  constructor
  · intro h
    obtain ⟨a,ha,_,⟨w,rfl⟩,e⟩ := Submodule.mem_sup.mp h
    have hc : coboundary L a = 0 := by
      have hx : coboundary L x.val = 0 := x.property.2
      have hw : coboundary L (ResidualRows.principal L w) = 0 := d1_d0 L w
      rw [← e,map_add,hw,add_zero] at hx
      exact hx
    exact ⟨⟨a,P.lc1 a ha,hc⟩,ha,w,(sub_eq_iff_eq_add'.mpr e.symm).symm⟩
  · rintro ⟨a,ha,w,e⟩
    exact Submodule.mem_sup.mpr
      ⟨a.val,ha,_,⟨w,rfl⟩,(sub_eq_iff_eq_add'.mp e.symm).symm⟩

theorem localComparison_iff (P : Positive L N) :
    LocalComparison P ↔ AtPlace P :=
  ⟨fun h => AtPlace.of_primitive h.primitive,fun h => LocalComparison.of_primitive h.primitive⟩

variable {A : Sites Γ S} {M : ∀ v, A.D v → Filter (A.D v)}
  (F : Diagram A L N M)

theorem local_iff : (∀ v, LocalComparison (F.pos v)) ↔ Local F :=
  forall_congr' (fun v => localComparison_iff (F.pos v))

theorem mem_iff (x : cycles L N) :
    x.val ∈ selmerCycles F ↔ (boundaries L N).mkQ x ∈ Sel F := by
  rw [mem_Sel]
  constructor
  · exact fun hx v => (localImage_iff (F.pos v) (restrictCycles F v x)).mp (hx.2.2 v)
  · exact fun h => ⟨x.property.1,x.property.2,fun v =>
      (localImage_iff (F.pos v) (restrictCycles F v x)).mpr (h v)⟩

/-- Retain the global cocycle and forget the local membership proofs. -/
def underlying : selmerCycles F →ₗ[k] cycles L N where
  toFun z := ⟨z.val,z.property.1,z.property.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def toSubgroup : selmerCycles F →ₗ[k] Sel F :=
  ((boundaries L N).mkQ ∘ₗ underlying F).codRestrict (Sel F) (fun z =>
    (mem_iff F (underlying F z)).mp z.property)

theorem toSubgroup_surjective : Function.Surjective (toSubgroup F) := by
  intro c
  obtain ⟨x,hx⟩ := (boundaries L N).mkQ_surjective c.val
  exact ⟨⟨x.val,(mem_iff F x).mpr (hx.symm ▸ c.property)⟩,Subtype.ext hx⟩

theorem ker_toSubgroup :
    LinearMap.range (globalBoundary F) = LinearMap.ker (toSubgroup F) := by
  ext z
  change (∃ w, globalBoundary F w = z) ↔ toSubgroup F z = 0
  constructor
  · rintro ⟨w,rfl⟩
    exact Subtype.ext ((class_zero (underlying F (globalBoundary F w))).mpr ⟨w,rfl⟩)
  · intro hz
    obtain ⟨w,hw⟩ := (class_zero (underlying F z)).mp (congrArg Subtype.val hz)
    exact ⟨w,Subtype.ext hw⟩

/-- Quotienting the residual Selmer cocycles by principal cochains
identifies their classes with the subgroup of ordinary H¹. -/
def equiv : GlobalSelmer F ≃ₗ[k] Sel F :=
  (Submodule.quotEquivOfEq _ _ (ker_toSubgroup F)).trans
    ((toSubgroup F).quotKerEquivOfSurjective (toSubgroup_surjective F))

theorem equiv_class (z : selmerCycles F) :
    (equiv F (classOfGlobal F z)).val = (boundaries L N).mkQ (underlying F z) := rfl

/-- Both ways of sending a closed fibre representative to the subgroup
give the class of its global component. -/
theorem equiv_fibre (y : LinearMap.ker F.differential₁) :
    equiv F (classOfGlobal F ⟨y.val.val.1,ResidualRows.global_mem F y.val y.property⟩) =
      toSel F y := rfl

/-- A specified global cochain represents the given subgroup element. -/
def Represents (x : Γ → W) (c : Sel F) : Prop :=
  ∃ z : cycles L N, z.val = x ∧ (boundaries L N).mkQ z = c.val

theorem represents_iff (x : Γ → W) (c : GlobalSelmer F) :
    (∃ z : selmerCycles F, z.val = x ∧ classOfGlobal F z = c) ↔
      Represents F x (equiv F c) := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨underlying F z,hz,(equiv_class F z).symm⟩
  · rintro ⟨z,hz,hc⟩
    have hm := (mem_iff F z).mpr (hc.symm ▸ (equiv F c).property)
    exact ⟨⟨z.val,hm⟩,hz,(equiv F).injective (Subtype.ext hc)⟩

/-- Transfer a chosen basis column by column. -/
def basis (e : Basis ι k (GlobalSelmer F)) : Basis ι k (Sel F) :=
  e.map (equiv F)

theorem basis_apply (e : Basis ι k (GlobalSelmer F)) (i : ι) :
    basis F e i = equiv F (e i) := Basis.map_apply _ _ _

/-- The given global cochains represent a residual Selmer basis precisely
when they represent a basis in the ordinary cohomology subgroup. -/
theorem globalColumns_iff (x : ι → Γ → W) :
    GlobalColumns F x ↔ ∃ e : Basis ι k (Sel F), ∀ i, Represents F (x i) (e i) := by
  constructor
  · rintro ⟨e,he⟩
    refine ⟨basis F e,fun i => ?_⟩
    rw [basis_apply]
    exact (represents_iff F _ _).mp (he i)
  · rintro ⟨e,he⟩
    refine ⟨e.map (equiv F).symm,fun i => ?_⟩
    apply (represents_iff F _ _).mpr
    rw [Basis.map_apply,LinearEquiv.apply_symm_apply]
    exact he i

/-- Coordinate form of the same statement for the row construction. -/
theorem globalBasis_iff (x : (ι → k) → Γ → W) :
    GlobalBasis F x ↔ ∃ e : (ι → k) ≃ₗ[k] Sel F, ∀ a, Represents F (x a) (e a) := by
  constructor
  · rintro ⟨e,he⟩
    exact ⟨e.trans (equiv F),fun a => (represents_iff F _ _).mp (he a)⟩
  · rintro ⟨e,he⟩
    refine ⟨e.trans (equiv F).symm,fun a => ?_⟩
    apply (represents_iff F _ _).mpr
    rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    exact he a

end Selmer.ResidualSelmerEquiv

#print axioms Selmer.ResidualSelmerEquiv.localImage_iff
#print axioms Selmer.ResidualSelmerEquiv.local_iff
#print axioms Selmer.ResidualSelmerEquiv.mem_iff
#print axioms Selmer.ResidualSelmerEquiv.equiv
#print axioms Selmer.ResidualSelmerEquiv.equiv_class
#print axioms Selmer.ResidualSelmerEquiv.equiv_fibre
#print axioms Selmer.ResidualSelmerEquiv.represents_iff
#print axioms Selmer.ResidualSelmerEquiv.basis_apply
#print axioms Selmer.ResidualSelmerEquiv.globalColumns_iff
#print axioms Selmer.ResidualSelmerEquiv.globalBasis_iff
