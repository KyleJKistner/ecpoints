import MRField.Release.QAProbeScalar
import MRField.Release.QAProbeBox
import MRField.Release.QAProbeScaled

/-! One fixed cleared projection and residual identification for an
entire collection of old panels. The grid action is the lattice action
twisted by the genuine character at the chosen anchor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6400
namespace QAProbe
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains MRChecks.Primitive
open Panel MRField.Orbit
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)

open MRChecks.Power

structure LatticeMap (A : SAV.AbVar k) (p t : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] where
  T : Type
  [add : AddCommGroup T]
  [mod : Module (Coeff.O p t) T]
  reg : regular (Coeff.pi p t) T
  f : Trace A p t →ₗ[Coeff.O p t] T
  full : ∀ y, ∃ n : ℕ, ∃ x, f x = Coeff.pi p t ^ n • y
  d : ℕ
  ρ : SAV.GK k →* Module.End (Coeff.O p t) T
  equiv : ∀ g x, ρ g (f x) = f (actionOn A p t g x)
  reduction : Residual p t T V

attribute [instance] LatticeMap.add LatticeMap.mod
namespace LatticeMap
variable {V : Type} [AddCommGroup V] (L : LatticeMap A p t V)

def digit : Digit p t (MRField.Geom A) V :=
  Digit.cleared L.f L.d L.reduction.red L.reg L.reduction.kill

variable (F) (j : Fin l) (ht : t ≤ m) (sign : Bool) (u v : F.Vertex)

def anchor : G₀ →* Module.End (Coeff.O p t) L.T where
  toFun g := scalar p t (turnAt F j ht sign u ((Arch.group k).symm g)) •
    L.ρ ((Arch.group k).symm g)
  map_one' := by rw [map_one,map_one,map_one,map_one,one_smul]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    simp only [map_mul,LinearMap.smul_apply,Module.End.mul_apply,map_smul,mul_smul]
    exact smul_comm _ _ _

def action : GridAction G₀ (Coeff.pi p t) (Fin l) L.T where
  base := L.anchor F j ht sign u
  a := slopeAt F j ht sign u v
  one i := by rw [slopeAt,map_one,map_one,digit_one]
  law := slopeAt_law F j ht sign u v

theorem base_apply (g : G₀) (x : Trace A p t) :
    (L.action F j ht sign u v).base g (L.f x) = L.f (original F j ht sign u g x) := by
  change scalar p t _ • L.ρ ((Arch.group k).symm g) (L.f x) = _
  rw [L.equiv,original,LinearMap.smul_apply,map_smul]

variable [Module (ZMod p) V] {B : Finset (Fin l)}

def side (out : j ∉ B) (z : (L.action F j ht sign u v).Coefficients j B) :
    Side G₀ (Coeff.pi p t) p j B V :=
  letI := Module.compHom V (residue p t)
  (L.action F j ht sign u v).side L.reg L.reduction.modPi out (residue p t)
    (residue_pi p t) (fun _ _ => rfl) z

def scale (out : j ∉ B) (z : (L.action F j ht sign u v).Coefficients j B) :
    (L.side F j ht sign u v out z).Scale A where
  f := L.f
  d := L.d
  full := L.full

theorem along (out : j ∉ B) (z : (L.action F j ht sign u v).Coefficients j B)
    (shift : Trace A p t) (R : Digit p t (MRField.Geom A) V) (eq : R = L.digit)
    (read : ∀ g, ∀ H ⊆ B, L.f (oldCoeff F j ht sign shift u v g H) =
      Coeff.pi p t ^ L.d • z.raw g H) :
    (L.scale F j ht sign u v out z).Along F ht sign shift u v R where
  digit := eq
  action := L.base_apply F j ht sign u v
  switches := by intros; rfl
  projected := read

end LatticeMap
end QAProbe

#print axioms QAProbe.LatticeMap.digit
#print axioms QAProbe.LatticeMap.action
#print axioms QAProbe.LatticeMap.base_apply
#print axioms QAProbe.LatticeMap.side
#print axioms QAProbe.LatticeMap.along
