import MRField.Release.ScoutLatRestrict
import MRField.Release.ScoutLatRoot

/-!
# Two tests using points in the ambient group

A witness need not be torsion. Only its differences lie in the finite
torsion levels. No continuity, compatibility, or cocycle law is required
of the choices of lifts made separately at the group elements.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200
namespace MRScout.Lattice
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G]
  {ρ σ : DiscreteAction G M} {α β : DiscreteAction G N} {γ : DiscreteAction G W}
  {L : Scale D E l} {R : Scale D E t} {P : Family D Z} {s : G → Z → Z}
open MRScout.Reduction
variable {U : Type} [CommGroup U] {J : Family D (Additive U)}
    {w : G → U → U} {χ : G → Additive U → Additive U}

def Test (ρ : DiscreteAction G M) (lift : N →+ W) (back : N →+ M) (x : G → W) : Prop :=
  ∃ pt : M, ∀ g, ∃ z : N, lift z = x g ∧ back z = ρ.boundary pt g

theorem Test.from_point {lift : N →+ W} {back : N →+ M} {x : G → W}
    (tl : ∀ g y, lift (α.act g y) = γ.act g (lift y))
    (tb : ∀ g y, back (α.act g y) = ρ.act g (back y))
    (hl : Surjective lift) (hx : ∃ pt : W, γ.boundary pt = x) :
    Test ρ lift back x := by
  obtain ⟨pt,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hl pt
  exact ⟨back v,fun g => ⟨α.boundary v g,by
    rw [DiscreteAction.boundary,map_sub,tl,DiscreteAction.boundary],
    by rw [DiscreteAction.boundary,map_sub,tb,DiscreteAction.boundary]⟩⟩

end MRScout.Lattice

set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
namespace MRScout.Lattice
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G]
  {ρ σ : DiscreteAction G M} {α β : DiscreteAction G N} {γ : DiscreteAction G W}
  {L : Scale D E l} {R : Scale D E t} {P : Family D Z} {s : G → Z → Z}
namespace Primary
variable {p e : ℕ} (h : Ramified ρ D p e)
local notation "X" => AddCommGroup.primaryComponent M p
local notation "j" => AddSubgroup.subtype (AddCommGroup.primaryComponent M p)
local notation "A" => operator p D
open MRScout.Reduction
variable {U : Type} [CommGroup U] {J : Family D (Additive U)}
  {w : G → U → U} {χ : G → Additive U → Additive U}
  {a : Scale (operator p D) E l} {b : Scale (operator p D) E t}
  (base : Pass.Law J ρ σ χ)
  (left : Carries a (action p ρ) α) (right : Carries b (action p σ) β)
  (bd : Bounded (pull (form h J) a b) c)
local notation "S" => pull (form h J) a b
local notation "Y" => Target S c
local notation "H" => parameter S c
local notation "cov" => Lattice.law (law h base) left right
local notation "τ" => Pass.act c cov
local notation "f" => quotient S c bd

theorem primitive (old : Vanishes J ρ σ w)
    {x : G → N} {y : G → Y} (hx : ∀ g, (E^r) (x g) = 0) (hy : ∀ g, (H^r) (y g) = 0)
    (tx : Test ρ (E^c) ((j).comp a.back) x) (ty : Test σ (f).q ((j).comp b.back) y) :
    ∃ z : G → U, IsLocallyConstant z ∧ ∀ g u, z g * w g (z u) / z (g*u) =
      (Descend.value f r (x g) ((τ).act g (y u))).toMul := by
  obtain ⟨x₀,hx₀⟩ := tx
  obtain ⟨y₀,hy₀⟩ := ty
  choose xv ax bx using hx₀
  choose yv ay by' using hy₀
  have kx (g : G) : (D^(r+c)) (ρ.boundary x₀ g) = 0 := by
    rw [← bx]
    exact (killed p).mp (a.upper (Descend.lifted (hx g) (ax g)))
  have ky (g : G) : (D^(r+c)) (σ.boundary y₀ g) = 0 := by
    rw [← by']
    exact (killed p).mp (b.upper (high f (by rw [ay]; exact hy g)))
  obtain ⟨z,lc,eq⟩ := old (r+c) x₀ y₀ kx ky
  refine ⟨z,lc,fun g u => ?_⟩
  have ea : (f).q (β.act g (yv u)) = (τ).act g (y u) :=
    congrArg ((τ).act g) (ay u)
  rw [eq,Descend.evaluate f _ _ (hx g) (Pass.levelled (Pass.stable c cov) g (hy u))
    (xv g) _ (ax g) ea,← bx,← by']
  change _ = (J.b (r+c) (j (a.back (xv g))) (j (b.back (β.act g (yv u))))).toMul
  rw [right.back]
  rfl

end Primary
end MRScout.Lattice
#print axioms MRScout.Lattice.Test.from_point
#print axioms MRScout.Lattice.Primary.primitive
