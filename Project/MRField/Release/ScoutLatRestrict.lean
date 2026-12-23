import MRField.Release.ScoutLatPrimary

/-!
# The original bounded radical survives restriction to p-primary torsion

Every parameter level is already in this subgroup, so restriction
does not lose any of the tests for the radical.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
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

include h in
theorem onto (sur : Surjective D) : Surjective A := by
  intro y
  obtain ⟨x,hx⟩ := sur y.val
  obtain ⟨n,hn⟩ := AddCommGroup.mem_primaryComponent.mp y.property
  have zero : (D^1) (p^n • x) = 0 := by rw [pow_one,map_nsmul,hx,hn]
  have inX : x ∈ X := AddCommGroup.mem_primaryComponent.mpr ⟨n+1,by
    rw [pow_succ',mul_smul]
    simpa only [pow_one] using h.killed zero⟩
  exact ⟨⟨x,inX⟩,Subtype.ext hx⟩

include h in
theorem full (x : M) (hx : (D^r) x = 0) : ∃ y : X, j y = x ∧ (A^r) y = 0 :=
  ⟨⟨x,AddCommGroup.mem_primaryComponent.mpr ⟨r,h.killed hx⟩⟩,rfl,(killed p).mpr hx⟩

def form (P : Family D Z) : Family A Z where
  onto := onto h P.onto
  b n x y := P.b n (j x) (j y)
  left n x y z hx hy hz := by
    rw [map_add,P.left n _ _ _ ((killed p).mp hx) ((killed p).mp hy) ((killed p).mp hz)]
  right n x y z hx hy hz := by
    rw [map_add,P.right n _ _ _ ((killed p).mp hx) ((killed p).mp hy) ((killed p).mp hz)]
  balance n x y hx hy := P.balance n _ _ ((killed p).mp hx) ((killed p).mp hy)
  step n x y hx hy := P.step n _ _ ((killed p).mp hx) ((killed p).mp hy)

theorem bound (bd : Bounded P c) : Bounded (form h P) c := by
  intro n y hy
  obtain ⟨ky,ey⟩ := (mem _).mp hy
  apply (killed p).mpr
  apply bd n
  refine ⟨(killed p).mp ky,fun x hx => ?_⟩
  obtain ⟨z,rfl,hz⟩ := full h x hx
  exact ey z hz

theorem law (base : Pass.Law P ρ σ s) :
    Pass.Law (form h P) (action p ρ) (action p σ) s where
  left := stable p base.left
  right := stable p base.right
  zero := base.zero
  move n g x y hx hy := base.move n g (j x) (j y) ((killed p).mp hx) ((killed p).mp hy)

end Primary
end MRScout.Lattice
#print axioms MRScout.Lattice.Primary.onto
#print axioms MRScout.Lattice.Primary.full
#print axioms MRScout.Lattice.Primary.bound
#print axioms MRScout.Lattice.Primary.law
