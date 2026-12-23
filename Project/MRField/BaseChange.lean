import MRField.Residual
import MRField.KummerCriterion
import MRField.Cohomology
import OAI.NumberTheory.ShaAV.Statement.Restrict

/-!
# Base change of twists and Kummer towers

The embedding of algebraic closures is part of the data. This includes
arbitrary embeddings into algebraic closures of completions.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace Change
open Orbit
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  (A : AbVar k) (p a : ℕ) [Fact p.Prime] (f : Lift k K L)

abbrev fibre (A : AbVar k) (p a : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra k K] :=
  Points p a (A.Point (AlgebraicClosure K))

abbrev D (A : AbVar k) (p a : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra k K] :=
  delta p a (A.Point (AlgebraicClosure K))

def embed : fibre A p a K →+ fibre A p a L := map (LastStep p a) (A.map f.top)

theorem injective : Function.Injective (embed A p a f) := by
  intro x y h
  exact Subtype.ext (funext fun i =>
    A.map_injective f.top (congrFun (congrArg Subtype.val h) i))

theorem delta_map (x : fibre A p a K) :
    embed A p a f (D A p a K x) = D A p a L (embed A p a f x) := by
  apply Subtype.ext
  funext i
  exact map_sub (A.map f.top) (x.val (generator (p^(a+1)) * i)) (x.val i)

variable {p a} (φ : GK K →* Indices p a) (hc : IsLocallyConstant φ)

abbrev model (φ : GK K →* Indices p a) (hc : IsLocallyConstant φ) :=
  twist (LastStep p a) (pointAction A K) φ hc

theorem local_char (hc : IsLocallyConstant φ) : IsLocallyConstant (φ.comp f.res) :=
  hc.comp_continuous f.continuous_res

theorem map_action (hc : IsLocallyConstant φ) (g : GK L) (x : fibre A p a K) :
    embed A p a f ((model A φ hc).act (f.res g) x) =
      (model A (φ.comp f.res) (local_char f φ hc)).act g (embed A p a f x) := by
  apply Subtype.ext
  funext i
  exact A.map_act f g (x.val ((φ (f.res g))⁻¹ * i))

theorem map_boundary (hc : IsLocallyConstant φ) (g : GK L) (x : fibre A p a K) :
    embed A p a f ((model A φ hc).boundary x (f.res g)) =
      (model A (φ.comp f.res) (local_char f φ hc)).boundary (embed A p a f x) g := by
  rw [DiscreteAction.boundary,DiscreteAction.boundary,map_sub,map_action]

def pull (p a : ℕ) [Fact p.Prime] (f : Lift k K L) :
    (GK K → fibre A p a K) →+ (GK L → fibre A p a L) where
  toFun z g := embed A p a f (z (f.res g))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem pull_cycles (hc : IsLocallyConstant φ) {z : GK K → fibre A p a K}
    (hz : z ∈ (model A φ hc).cycles) :
    pull A p a f z ∈ (model A (φ.comp f.res) (local_char f φ hc)).cycles := by
  refine ⟨(hz.1.comp_continuous f.continuous_res).comp (embed A p a f),fun g t => ?_⟩
  change embed A p a f (z (f.res (g*t))) = _
  rw [map_mul,hz.2,map_add,map_action]
  rfl

def restrict (hc : IsLocallyConstant φ) (T : Division (model A φ hc) (D A p a K)) :
    Division (model A (φ.comp f.res) (local_char f φ hc)) (D A p a L) where
  y n := embed A p a f (T.y n)
  fixed g := by
    rw [← map_action A f φ hc,T.fixed]
  step n := by rw [← delta_map,T.step]

theorem restrict_z (hc : IsLocallyConstant φ) (T : Division (model A φ hc) (D A p a K))
    (n : ℕ) : (restrict A f φ hc T).z n = pull A p a f (T.z n) :=
  funext fun g => (map_boundary A f φ hc g (T.y n)).symm

end Change
end MRField
#print axioms MRField.Change.restrict_z
