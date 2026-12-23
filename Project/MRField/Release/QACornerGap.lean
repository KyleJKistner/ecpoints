import MRField.Release.QACornerTower

/-!
# The precision gap on a group of literal allowed cochains

The working group is an additive subgroup of functions on the global
group. Apply the comparison and the length window once, then reduce
the answer to the required upper precision before choosing lifts.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
namespace QACorner
open MRField MRField.LiftGap MRChecks MRChecks.Power MRChecks.Cochains
open Finset

theorem gap_to_upper {B C : Type} [AddCommGroup B] [AddCommGroup C]
    (D : AddMonoid.End B) [Finite D.ker] {E : AddMonoid.End C}
    {l b N n m : ℕ} (c : Compare D E l) (gap : Windows.free (lengths D) b N)
    (enough : l+m ≤ N) (lo : b+l ≤ n) (hi : n ≤ m) (x : C) (hx : (E^n) x = 0) :
    ∃ y : C, (E^m) y = 0 ∧ (E^(b+l+(m-n))) y = (E^(b+l)) x := by
  obtain ⟨z,k,e⟩ := across D gap c lo (by omega) x hx
  refine ⟨(E^(N-l-m)) z,?_,?_⟩
  · rw [← end_mul,← pow_add,show m+(N-l-m) = N-l by omega,k]
  · rw [← end_mul,← pow_add,show b+l+(m-n)+(N-l-m) = N-n+b by omega,e]

namespace Readings
variable {G R U M : Type} [Group G] [TopologicalSpace G] [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup M]
    {π : R} {D : AddMonoid.End M} (r : Readings π U D) (ρ : DiscreteAction G M)
    {Place : Type} {A : Place → Type} (τ : ∀ v, A v → G) (P : ∀ v, Submodule R (A v → U))

def FiniteAt (n : ℕ) (w : G → M) := ∀ v, ∃ u ∈ P v, ∀ g, w (τ v g) = r.value n (u g)

/-- Local comparison at the lower and upper levels. The entry test
is only needed on the lower kernel. The finite representative in the
other direction is only needed on the upper kernel. -/
structure Space (n m : ℕ) where
  allowed : AddSubgroup (G → M)
  E : AddMonoid.End allowed
  pointwise : ∀ u g, (E u).val g = D (u.val g)
  enter : ∀ w : G → M, ρ.crossed w → (∀ g, (D^n) (w g) = 0) →
    r.FiniteAt τ P n w → w ∈ allowed
  crossed : ∀ w ∈ allowed, ρ.crossed w
  finite : ∀ w ∈ allowed, (∀ g, (D^m) (w g) = 0) → r.FiniteAt τ P m w

variable {ρ τ P r} {n m : ℕ} (T : r.Space ρ τ P n m)

theorem Space.power (u : T.allowed) (j : ℕ) (g : G) :
    ((T.E^j) u).val g = (D^j) (u.val g) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ j ih => rw [pow_succ' T.E,pow_succ' D,end_mul,end_mul,T.pointwise,ih]

theorem Space.killed (u : T.allowed) (j : ℕ) :
    (T.E^j) u = 0 ↔ ∀ g, (D^j) (u.val g) = 0 := by
  rw [Subtype.ext_iff,funext_iff]
  simp only [T.power]
  rfl

theorem Space.raise {Z : Type} [AddCommGroup Z] (d : AddMonoid.End Z) [Finite d.ker]
    {l b N : ℕ} (c : Compare d T.E l) (gap : Windows.free (lengths d) b N)
    (enough : l+m ≤ N) (lo : b+l+2 ≤ n) (hi : n ≤ m) (f : G → U)
    (cf : ρ.crossed (r.value n ∘ f)) (lf : r.FiniteAt τ P n (r.value n ∘ f)) :
    ∃ x : G → U, ρ.crossed (r.value m ∘ x) ∧ r.FiniteAt τ P m (r.value m ∘ x) ∧
      ∀ g, x g - f g ∈ multiples π 2 U := by
  let a : T.allowed := ⟨_,T.enter _ cf (fun g => r.killed n (f g)) lf⟩
  have ka : (T.E^n) a = 0 := (T.killed a n).mpr (fun g => r.killed _ _)
  obtain ⟨y,ky,ey⟩ := gap_to_upper d c gap enough (by omega) hi a ka
  have k := (T.killed y m).mp ky
  choose x ex using fun g => r.onto m (y.val g) (k g)
  have eq : r.value m ∘ x = y.val := funext ex
  refine ⟨x,eq.symm ▸ T.crossed _ y.property,eq.symm ▸ T.finite _ y.property k,?_⟩
  intro g
  apply r.nearby (n := m) (d := b+l+(m-n)) (by omega)
  rw [ex]
  have e := congrArg (fun z : T.allowed => z.val g) ey
  rw [T.power,T.power] at e
  rw [e,pow_add D (b+l),end_mul]
  have em := r.lower n (m-n) (f g)
  rw [Nat.add_sub_of_le hi] at em
  rw [em]
  rfl

end Readings
end QACorner
#print axioms QACorner.gap_to_upper
#print axioms QACorner.Readings.Space.killed
#print axioms QACorner.Readings.Space.raise
