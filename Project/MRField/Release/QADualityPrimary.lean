import MRField.Release.QADualityGeometry
import MRField.Release.ScoutLatApprox

/-!
# Primary operators with simultaneous finite-level realizations

The same integral representative works for every character at a given
precision. Each representative preserves every local test in the sense
of MRField, a stronger property than equivariance at a single character.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
namespace QADuality
open AlgebraicGeometry CategoryTheory MRField Orbit MRScout.Abelian MRScout.Lattice
open scoped Classical

def restrictRing (p : ℕ) (M : Type) [AddCommGroup M] :
    AddMonoid.End M →+* AddMonoid.End (AddCommGroup.primaryComponent M p) where
  toFun := Primary.operator p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable {k K : Type} [Field k] [Field K] [Algebra k K] (A : SAV.AbVar k)
    {p a : ℕ} [Fact p.Prime]
abbrev Tors (A : SAV.AbVar k) (p a : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra k K] :=
  ↥(AddCommGroup.primaryComponent (Change.fibre A p a K) p)
abbrev param (A : SAV.AbVar k) (p a : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra k K] :=
  Primary.operator p (Change.D A p a K)
local notation "G" => SAV.GK K
local notation "V" => Change.fibre A p a K
local notation "D" => Change.D A p a K
local notation "X" => Tors A p a K
local notation "π₀" => param A p a K

def geometric (p a : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra k K] :
    CategoryTheory.End (group A) →+* AddMonoid.End (Tors A p a K) :=
  (restrictRing p _).comp (geom A p a K)

def simultaneous (p a : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra k K] :
    Subring (AddMonoid.End (Change.fibre A p a K)) where
  carrier := {u | ∀ (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ),
    u ∈ ambient A φ hc}
  zero_mem' φ hc := (ambient A φ hc).zero_mem
  one_mem' φ hc := (ambient A φ hc).one_mem
  add_mem' hu hv φ hc := (ambient A φ hc).add_mem (hu φ hc) (hv φ hc)
  neg_mem' hu φ hc := (ambient A φ hc).neg_mem (hu φ hc)
  mul_mem' hu hv φ hc := (ambient A φ hc).mul_mem (hu φ hc) (hv φ hc)

structure Effective (u : AddMonoid.End X) : Prop where
  comm : Commute u π₀
  approx (n : ℕ) : ∃ U : AddMonoid.End V, U ∈ simultaneous A p a K ∧
    ∀ x : X, (π₀^n) x = 0 → (u x).val = U x.val

namespace Effective
variable {A} {u v : AddMonoid.End (Tors A p a K)}

theorem of_ambient (U : AddMonoid.End V) (h : U ∈ simultaneous A p a K) :
    Effective A (Primary.operator p U) := by
  have hU : Preserves A (1 : G →* Indices p a) (IsLocallyConstant.const _) U := h _ _
  exact ⟨hU.comm.map (restrictRing p _),fun _ => ⟨U,h,fun _ _ => rfl⟩⟩

theorem geom (f : CategoryTheory.End (group A)) :
    Effective A (geometric A p a K f) :=
  of_ambient _ (fun φ hc => geom_preserves A f φ hc)

theorem parameter : Effective A π₀ :=
  of_ambient _ (fun φ hc => delta_preserves A φ hc)

theorem realized (h : Effective A u) (φ : G →* Indices p a) (hc : IsLocallyConstant φ) :
    Primary.Realized (Change.model A φ hc) D u := by
  intro n
  obtain ⟨U,hU,e⟩ := h.approx n
  exact ⟨U,(show Preserves A φ hc U from hU φ hc).stable,e⟩

theorem at_level (h : Effective A u) {n : ℕ} {x : X} (hx : (π₀^n) x = 0) :
    (π₀^n) (u x) = 0 := by
  rw [← end_mul,(h.comm.pow_right n).symm.eq,end_mul,hx,map_zero]

theorem add (hu : Effective A u) (hv : Effective A v) : Effective A (u+v) := by
  refine ⟨hu.comm.add_left hv.comm, fun n => ?_⟩
  obtain ⟨U,hU,e⟩ := hu.approx n
  obtain ⟨W,hW,b⟩ := hv.approx n
  exact ⟨U+W,(simultaneous A p a K).add_mem hU hW,fun x hx =>
    congrArg₂ (· + ·) (e x hx) (b x hx)⟩

theorem neg (hu : Effective A u) : Effective A (-u) := by
  refine ⟨hu.comm.neg_left, fun n => ?_⟩
  obtain ⟨U,hU,e⟩ := hu.approx n
  exact ⟨-U,(simultaneous A p a K).neg_mem hU,fun x hx => congrArg Neg.neg (e x hx)⟩

theorem mul (hu : Effective A u) (hv : Effective A v) : Effective A (u*v) := by
  refine ⟨hu.comm.mul_left hv.comm, fun n => ?_⟩
  obtain ⟨U,hU,e⟩ := hu.approx n
  obtain ⟨W,hW,b⟩ := hv.approx n
  exact ⟨U*W,(simultaneous A p a K).mul_mem hU hW,fun x hx =>
    (e _ (hv.at_level hx)).trans (congrArg U (b x hx))⟩

theorem one : Effective A (1 : AddMonoid.End X) :=
  of_ambient 1 (simultaneous A p a K).one_mem

theorem zero : Effective A (0 : AddMonoid.End X) :=
  of_ambient 0 (simultaneous A p a K).zero_mem

theorem pow (hu : Effective A u) (m : ℕ) : Effective A (u^m) := by
  induction m with
  | zero => rw [pow_zero]; exact one
  | succ m ih => rw [pow_succ]; exact ih.mul hu

theorem allowed (hu : Effective A u) (φ : G →* Indices p a) (hc : IsLocallyConstant φ)
    {n : ℕ} (z : G → X) (hz : ∀ g, (π₀^n) (z g) = 0)
    (h : (fun g => (z g).val) ∈ Change.allowed A φ hc) :
    (fun g => (u (z g)).val) ∈ Change.allowed A φ hc := by
  obtain ⟨U,hU,e⟩ := hu.approx n
  rw [show (fun g => (u (z g)).val) = fun g => U (z g).val from funext fun g => e _ (hz g)]
  exact (show Preserves A φ hc U from hU φ hc).allowed h

theorem test (hu : Effective A u) (φ : G →* Indices p a) (hc : IsLocallyConstant φ)
    {B : Type} [Field B] [Algebra k B] (w : SAV.Lift k K B)
    {n : ℕ} (z : G → X) (hz : ∀ g, (π₀^n) (z g) = 0)
    (h : (fun g => (z g).val) ∈ Change.test A φ hc w) :
    (fun g => (u (z g)).val) ∈ Change.test A φ hc w := by
  obtain ⟨U,hU,e⟩ := hu.approx n
  rw [show (fun g => (u (z g)).val) = fun g => U (z g).val from funext fun g => e _ (hz g)]
  exact (show Preserves A φ hc U from hU φ hc).test w h

end Effective
end QADuality
#print axioms QADuality.Effective.geom
#print axioms QADuality.Effective.parameter
#print axioms QADuality.Effective.realized
#print axioms QADuality.Effective.mul
#print axioms QADuality.Effective.allowed
#print axioms QADuality.Effective.test
