import MRField.Release.ScoutLatPrimitive
import MRField.Release.ScoutLatOrder
import MRField.Release.ScoutLoss
import MRField.Release.ScoutNinety

/-!
# The final character value and the primitive have the original precision

The denominator used internally for the two lifts disappears from the
root order. The left module and its ramification determine the exponent.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
namespace MRScout.Lattice
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G]
  {ρ σ : DiscreteAction G M} {α β : DiscreteAction G N} {γ : DiscreteAction G W}
  {L : Scale D E l} {R : Scale D E t} {P : Family D Z} {s : G → Z → Z}
open MRScout.Reduction
open OAI.NumberTheory.Transcendence.Arith.CentralLift

variable {p e m : ℕ} {U : Type} [CommGroup U] {J : Family D (Additive U)}

theorem exponent (h : Ramified ρ D p e) (f : Cover J E c) (x : M) (y : N)
    (hx : (D^r) x = 0) (hy : (E^r) y = 0) (hm : r ≤ e * m) :
    (Descend.value f r x y).toMul ^ (p^m) = 1 := by
  have kill : p^m • x = 0 := (Loss.exact_power h m x).mp (up hm hx)
  have eq : p^m • (⟨x,hx⟩ : level D r) = 0 := Subtype.ext kill
  let g := Descend.dual f r (⟨y,hy⟩ : level E r)
  have he : p^m • g (⟨x,hx⟩ : level D r) = 0 := by rw [← map_nsmul,eq,map_zero]
  exact congrArg Additive.toMul he

variable {K : Type} [Field K] [CharZero K] [hp : Fact p.Prime]
local notation "A" => SAV.GK K
local notation "Ω" => (AlgebraicClosure K)ˣ
local notation "χ" => spin (F := K) (L := AlgebraicClosure K)
variable {a b : DiscreteAction (SAV.GK K) M} {B : Family D (Additive (AlgebraicClosure K)ˣ)}
    (cov : Pass.Law B a b (fun g z => Additive.ofMul (spin g z.toMul)))
    (bd : Bounded B c)
local notation "Y" => Target B c
local notation "H" => parameter B c
local notation "τ" => Pass.act c cov

theorem Vanishes.complete (h : Vanishes B a b (fun g z => χ g z))
    (ram : Ramified (G := SAV.GK K) a D p e) (hm : r ≤ e*m)
    {x : A → M} {y : A → Y} (xa : ∃ t, a.boundary t = x) (yb : ∃ t, (τ).boundary t = y)
    (hx : ∀ g, (D^r) (x g) = 0) (hy : ∀ g, (H^r) (y g) = 0) :
    ∃ z : A → Ω, IsLocallyConstant z ∧ (∀ g, z g ^ (p^m) = 1) ∧
      ∀ g u, z g * χ g (z u) / z (g*u) =
        (Descend.value (quotient B c bd) r (x g) ((τ).act g (y u))).toMul := by
  obtain ⟨z,lc,eq⟩ := h.primitive cov bd xa yb hx hy
  exact Roots.normalize (pow_pos hp.out.pos m) z lc _ eq (fun g u =>
    exponent ram (quotient B c bd) _ _ (hx g)
      (Pass.levelled (Pass.stable c cov) g (hy u)) hm)

end MRScout.Lattice
#print axioms MRScout.Lattice.exponent
#print axioms MRScout.Lattice.Vanishes.complete
