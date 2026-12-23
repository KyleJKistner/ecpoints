import MRField.Release.ScoutOrientScale

/-!
# Move the geometric orientation factor onto the unramified digit

Rescaling the two factors inversely leaves the actual local cup unchanged.
No change of local cohomology representatives is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 6800
namespace MRScout.Orient
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.LocalCyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Function Filter Topology
open Multiplicative
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] {p ℓ : ℕ}
    [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "π" => resK K ι
local notation "R" => resCard K ι
local notation "Q" => Qpbar ℓ
local notation "V" => finPlace K ι
local notation "χ" => MonoidHom.comp (tateLine K p) (resK K ι)
local notation "C" => completionConditions (K := K) (p := p) ι
variable {n j : ℕ} [NeZero n]

theorem unit_mul (hp : p ∣ n) (b : (ZMod n)ˣ) :
    (-(b.val.val : ZMod p)) * (-(b⁻¹).val.val : ZMod p) = 1 := by
  rw [neg_mul_neg]
  have e := congrArg (ZMod.castHom hp (ZMod p)) (Units.mul_inv b)
  rw [map_mul,map_one] at e
  convert e using 1
  simp only [ZMod.castHom_apply, ZMod.cast_eq_val]

variable {ι} {u v r t : ZMod p} {d : Mark.Data K p ι} {w : cycles ((tateLine K p).comp (resK K ι)) (𝓝)}

theorem shift (e : u*v = 1) (h : Mark.Reads ι d w (r*u) t) :
    Mark.Reads ι d w r (u*t) := by
  obtain ⟨a,z,g,ca,hi,lz,cz,iz,geo,ev,cup⟩ := h
  refine ⟨fun x => v*a x,fun x => u*z x,g,?_,?_,?_,?_,?_,geo,?_,?_⟩
  all_goals beta_reduce
  · intro x y
    rw [ca,mul_add]
  · intro x hx
    rw [hi x hx]
    linear_combination (r * (d.character (π x)).toAdd) * e
  · exact fun x => (lz x).mono fun _ eq => congrArg (u*·) eq
  · funext x y
    have eq := congrFun (congrFun cz x) y
    simp only [s1,Pi.zero_apply] at eq ⊢
    linear_combination u * eq
  · intro x hx
    rw [iz x hx,mul_zero]
  · rw [ev]
  · intro x y
    rw [cup]
    linear_combination -(a x * (tateLine K p (π x) * z y)) * e

end MRScout.Orient
#print axioms MRScout.Orient.unit_mul
#print axioms MRScout.Orient.shift

