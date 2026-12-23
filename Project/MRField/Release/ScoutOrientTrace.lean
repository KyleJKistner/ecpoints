import MRField.Release.ScoutOrientReading

/-!
# The sampled power is exactly the signed reading

A global function on the finite quotient need only restrict to a
one-cocycle at this prime. Its value on a powered geometric Frobenius
already includes the sign and the power in the marking.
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

variable {ι} {N : ℕ} [NeZero N]

theorem reduce_weight (hp : p ∣ n) (d : n ∣ N) (a : (ZMod N)ˣ) :
    ((ZMod.unitsMap d a).val.val : ZMod p) = a.val.val := by
  have e : ((ZMod.unitsMap d a).val.val : ZMod n) = (a.val.val : ZMod n) := by
    rw [ZMod.natCast_zmod_val,ZMod.natCast_val,← ZMod.unitsMap_val d]
  simpa only [map_natCast] using congrArg (ZMod.castHom hp (ZMod p)) e

variable (s : Single K p n ι)

omit [NeZero n] in
include s in
theorem local_power {z : G → ZMod p} (cz : s1 χ z = 0) (t : G) (a : ℕ) :
    z (t ^ a) = -(a : ZMod p) * z t⁻¹ := by
  have hq : p*((n/p)*s.quotient)+1 = R := by
    rw [← mul_assoc,Nat.mul_div_cancel' s.multiple,s.cardinal]
  have add (g h : G) : z (g*h) = z g + z h := by
    have e := congrFun (congrFun cz g) h
    rw [s1,Pi.zero_apply,Pi.zero_apply,MonoidHom.comp_apply,Mark.fixed ι s.prime_to hq,
      one_mul,sub_add_eq_add_sub,sub_eq_zero,add_comm] at e
    exact e.symm
  let φ : G →* Multiplicative (ZMod p) := MonoidHom.mk' (fun x => ofAdd (z x)) (fun x y =>
    congrArg ofAdd (add x y))
  change (φ (t^a)).toAdd = -(a : ZMod p) * (φ t⁻¹).toAdd
  rw [map_pow,map_inv,toAdd_pow,toAdd_inv,neg_mul_neg,nsmul_eq_mul]

variable {D : Type*} [Group D] {s} {ζ : L} {hζ : IsPrimitiveRoot ζ n}
    {i : K →+* L} {σ : GK L} {d : n ∣ N} {a : (ZMod N)ˣ}
    {y : GK K →* Multiplicative (ZMod p)} {hy : LC₁ (𝓝) y}
    {w : cycles ((tateLine K p).comp (resK K ι)) (𝓝)} {r : ZMod p}

def Probe (y : GK K →* Multiplicative (ZMod p)) (w : cycles χ (𝓝)) (r : ZMod p)
    (ρ : G →* D) (f : D → ZMod p) (x : D) : Prop :=
  ∃ (u : G → ZMod p) (t : G),
    (∀ g h, u (g*h) = u g + u h) ∧
    (∀ g : G, g.val ∈ Arith.Local.inertia ℓ → u g = r*(y (π g)).toAdd) ∧
    LC₁ (𝓝) (f ∘ ρ) ∧ s1 χ (f ∘ ρ) = 0 ∧
    (∀ g : G, g.val ∈ Arith.Local.inertia ℓ → f (ρ g) = 0) ∧
    IsGeoFrob t.val R ∧ ρ t = x ∧
    (∀ g h, w.val g h = u g * (tateLine K p (π g) * f (ρ h)))

namespace Marking
variable (m : Marking ι s hζ i σ (ZMod.unitsMap d a))
    (match_y : Match (galCharacter y hy) (s.factor ^ (n/p)))
    {ρ : localGal K ι →* D} {f : D → ZMod p} {x : D}
include match_y

theorem sampled (h : Probe y w r ρ f x) :
    Mark.Reads ι m.data w r (f (x ^ a.val.val)) := by
  obtain ⟨u,t,cu,hi,lz,cz,iz,geo,rfl,cup⟩ := h
  rw [← map_pow]
  change Mark.Reads ι m.data w r ((f ∘ ρ) (t^a.val.val))
  rw [local_power s cz,← reduce_weight s.multiple d a]
  apply m.weighted match_y
  exact ⟨u,f ∘ ρ,t,cu,hi,lz,cz,iz,geo,rfl,cup⟩

include m in
theorem sampled_term {z : GK K → GK K → qbarˣ} (eq : UnitLocal.compares ι z w.val)
    (h : Probe y w r ρ f x) :
    AnyPlace.term ι z r (f (x ^ a.val.val)) :=
  ⟨m.data,w,eq,m.sampled match_y h⟩

end Marking
end MRScout.Orient
#print axioms MRScout.Orient.reduce_weight
#print axioms MRScout.Orient.local_power
#print axioms MRScout.Orient.Marking.sampled
#print axioms MRScout.Orient.Marking.sampled_term

