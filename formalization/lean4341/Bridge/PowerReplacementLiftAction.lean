import Bridge.PowerReplacementLiftLaw

/-!
# Global characters before projection

The projection of every full cyclic generator gives exactly the
selected factor of the projected array with the same orientation.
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
namespace ArrayData.MarkLift
variable {G : Type} [CommGroup G] {A : ArrayData E p d m} {ℓ : G →* Sampling.Cyclic p (d+1)}
  (R : A.MarkLift ℓ) (D : Orientation) (I : Finset Nat.Primes)

def place (x : R.Full I) (i : Fin m) := (x.1.1 i).val

variable (x : R.Full I)

theorem inBand (i : Fin m) :
    R.place I x i ∈ (R.levels.band i).primes ∧ p.val^(R.levels.h i+1) ∣ (R.place I x i).val-1 :=
  R.levels.allowed (R.down I x).1 i

theorem divides (i : Fin m) : orderOf (x.2 i).val ∣ (R.place I x i).val-1 := by
  rw [(R.info i).order_eq]
  exact (R.inBand I x i).2

def factor (i : Fin m) : GQ →* G := D.factor (R.place I x i) (x.2 i).val (R.divides I x i)

theorem projection (i : Fin m) :
    ℓ.comp (R.factor D I x i) = A.factorAt D (R.down I x).1 i :=
  D.factor_map (R.place I x i) (x.2 i).val (R.divides I x i)
    (A.direction_dvd (R.down I x).1 i)

theorem inertiaImage (i : Fin m) :
    (North.inertia (R.place I x i)).map ((R.factor D I x i).comp (North.loc (R.place I x i))) =
      R.sub i :=
  (D.inertia (R.place I x i) (x.2 i).val (R.divides I x i)).trans (x.2 i).property

def assemble (β : GQ →* G) := β * ∏ i, R.factor D I x i

theorem project_assemble {β : GQ →* G} (base : ℓ.comp β = A.base.seed) :
    ℓ.comp (R.assemble D I x β) = (A.skeleton D (R.down I x).1).seed := by
  rw [A.seed_product,← base]
  apply MonoidHom.ext
  intro g
  simp only [assemble,MonoidHom.comp_apply,MonoidHom.mul_apply,MonoidHom.finsetProd_apply,
    map_mul,map_prod]
  exact congrArg (ℓ (β g) * ·) (Finset.prod_congr rfl fun i _ =>
    DFunLike.congr_fun (R.projection D I x i) g)

theorem inertia_full {β : GQ →* G} (i : Fin m)
    (empty : ∀ g ∈ inertia (R.place I x i), β (North.loc (R.place I x i) g) = 1)
    (g : GLoc (R.place I x i)) (hg : g ∈ inertia (R.place I x i)) :
    R.assemble D I x β (North.loc (R.place I x i) g) =
      R.factor D I x i (North.loc (R.place I x i) g) := by
  rw [assemble,MonoidHom.mul_apply,empty _ hg,one_mul,MonoidHom.finsetProd_apply,
    Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  intro j _ ne
  exact D.away _ _ (R.divides I x j) _ (fun h =>
    ne (A.separate_places (R.down I x).1 (Eq.symm h))) g hg

theorem inertia_remaining (β : GQ →* G) (v : Nat.Primes)
    (hv : v ∉ Set.range (R.place I x)) (g : GLoc v) (hg : g ∈ inertia v) :
    R.assemble D I x β (North.loc v g) = β (North.loc v g) := by
  rw [assemble,MonoidHom.mul_apply,MonoidHom.finsetProd_apply,Finset.prod_eq_one,mul_one]
  exact fun i _ => D.away _ _ (R.divides I x i) v (fun h => hv ⟨i,Eq.symm h⟩) g hg

end ArrayData.MarkLift
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.projection
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.inertiaImage
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.project_assemble
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.inertia_full
