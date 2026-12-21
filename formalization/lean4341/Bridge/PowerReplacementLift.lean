import Bridge.PowerReplacementFibres

/-!
# Decomposing the full abelian marks

The label vector is indexed by the actual retained primes. Splitting
off the extra lifts changes neither the primes nor that vector.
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
namespace ArrayData
variable {G : Type} [CommGroup G] (A : ArrayData E p d m) (I : Finset Nat.Primes)

def domain (q : A.PrimeRow) := I ∪ Finset.univ.image (fun i => (q i).val)

abbrev Body := Σ q : A.PrimeRow, Inputs p d (A.domain I q)

def groupData : A.Marked I ≃ A.Body I × A.Directions where
  toFun x := (⟨x.1.1,x.2⟩,x.1.2)
  invFun x := ⟨(x.1.1,x.2),x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

structure MarkLift (ℓ : G →* Sampling.Cyclic p (d+1)) where
  levels : A.Levels
  sub : Fin m → Subgroup G
  info : ∀ i, InertiaType ℓ (sub i) (levels.h i) (A.panel i).n

namespace MarkLift
variable {A} {ℓ : G →* Sampling.Cyclic p (d+1)} (R : A.MarkLift ℓ)

abbrev Marks := ∀ i, Generator (R.sub i)
abbrev Extra := ∀ i, Residue ℓ (R.sub i)
abbrev Full := A.Body I × R.Marks

def directions (g : R.Marks) : A.Directions := fun i => (R.info i).project (g i)

def down (x : R.Full I) : A.Marked I := ⟨(x.1.1,R.directions x.2),x.1.2⟩

theorem direction_value (x : R.Full I) (i : Fin m) :
    ((R.down I x).1.2 i).val = ℓ (x.2 i).val := rfl

variable [Fintype G]

def decompose : R.Marks ≃ A.Directions × R.Extra where
  toFun g := (R.directions g,fun i => (R.info i).remainder (g i))
  invFun t i := (R.info i).split.symm (t.1 i,t.2 i)
  left_inv g := funext fun i => (R.info i).split.symm_apply_apply (g i)
  right_inv t := Prod.ext
    (funext fun i => congrArg Prod.fst ((R.info i).split.apply_symm_apply (t.1 i,t.2 i)))
    (funext fun i => congrArg Prod.snd ((R.info i).split.apply_symm_apply (t.1 i,t.2 i)))

def separate : R.Full I ≃ A.Marked I × R.Extra :=
  (((Equiv.prodCongr (Equiv.refl _) R.decompose).trans
    (Equiv.prodAssoc _ _ _).symm).trans
    (Equiv.prodCongr (A.groupData I).symm (Equiv.refl _)))

theorem separate_fst (x : R.Full I) : (R.separate I x).1 = R.down I x := rfl

theorem extra_card : Fintype.card R.Extra = ∏ i, p.val^(R.levels.h i - (A.panel i).n) := by
  unfold Extra
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => (R.info i).kernel_size

theorem marks_card : Fintype.card R.Marks =
    Fintype.card A.Directions * Fintype.card R.Extra := by
  rw [Fintype.card_congr R.decompose,Fintype.card_prod]

theorem all_directions : Fintype.card R.Marks = ∏ i, p.val^(R.levels.h i) * (p.val-1) := by
  unfold Marks
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(R.info i).count (A.panel i).le,mul_right_comm,← pow_add,
    Nat.add_sub_of_le (R.levels.le i)]

omit [Fintype G] in
theorem nonempty_extra : Nonempty R.Extra := ⟨fun _ => 1⟩

end MarkLift
end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.decompose
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.separate
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.all_directions
