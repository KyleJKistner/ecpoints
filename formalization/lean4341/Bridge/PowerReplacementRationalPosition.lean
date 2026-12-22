import Bridge.PowerReplacementRationalAffine

/-!
# The affine p-element event as a single orbit

Identical subgroups attached to different points are counted once.
The indexing type is finite even if the original group is infinite.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology
namespace Affine
open Subgroup MulAction
open scoped Pointwise
variable {G Y : Type*} [Group G] [Group Y]
    (p : Nat.Primes) (f : G →* Y) (X : Type*) [MulAction G X]

abbrev Positions := Set.range (block p f X)

def atPosition (i : Positions p f X) : Subgroup G := i.val

def position (j : Sylow p.val Y) (x : X) : Positions p f X :=
  ⟨_,(j,x),rfl⟩

variable [Finite Y] (hY : Nat.card Y ∣ p.val * (p.val^2 - 1))
include hY

theorem position_count [Finite X] :
    Nat.card (Positions p f X) ≤ (p.val+1) * Nat.card X := by
  apply (Nat.card_le_card_of_surjective (Set.rangeFactorization (block p f X)) Set.rangeFactorization_surjective).trans
  rw [Nat.card_prod]
  exact Nat.mul_le_mul_right _ (sylow_count p hY)

variable (h : Transport f X)
include h

theorem position_orbit : Orbit (common f X) (atPosition p f X) where
  le := by
    rintro ⟨_,u,rfl⟩
    exact common_le p f X u
  unique := by
    rintro x ⟨_,u,rfl⟩ ⟨_,v,rfl⟩ hn hu hv
    exact Subtype.ext (le_antisymm
      (unique_le p f X h hY (u:=u) (v:=v) hn hu hv)
      (unique_le p f X h hY (u:=v) (v:=u) hn hv hu))
  transitive := by
    rintro ⟨_,⟨s,x⟩,rfl⟩ ⟨_,⟨t,y⟩,rfl⟩
    obtain ⟨b,rfl⟩ := MulAction.exists_smul_eq Y s t
    obtain ⟨a,rfl,rfl⟩ := h.fibre b x y
    exact ⟨a,conjugate p f X s x a⟩

theorem position_star (g : G) :
    star (common f X) (atPosition p f X) g ↔
    ((f g) ^ p.val = 1 ∧ f g ≠ 1) ∧ ∃ x : X, g • x = x := by
  constructor
  · rintro ⟨⟨_,⟨i,x⟩,rfl⟩,hi,hn⟩
    have hb : g ∈ block p f X (i,x) := hi
    exact ⟨⟨sylow_pow p hY i hb.1,nontrivial p f X h hb hn⟩,x,hb.2⟩
  · rintro ⟨⟨he,ne⟩,x,hx⟩
    obtain ⟨i,hi⟩ := in_sylow p he ne
    exact ⟨position p f X i x,⟨hi,hx⟩,fun h => ne ((common_iff f X g).mp h).1⟩

end Affine
end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.Affine.position_count
#print axioms ECPoints.Exclusion.PrimeIdeals.Affine.position_orbit
#print axioms ECPoints.Exclusion.PrimeIdeals.Affine.position_star
