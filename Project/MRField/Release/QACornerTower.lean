import MRField.Release.QACornerDecompose
import MRField.Release.QACornerCore

/-!
# Integral readings and actual finite parameter kernels

The inverse-limit readings are allowed to live in *any* of the working
lattices. Successive readings are related by the parameter, and the
single upper action law supplies the top projection and its reduction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5300
namespace QACorner
open Finset MRField MRChecks MRChecks.Power MRChecks.Action
open MRChecks.Expansion MRChecks.Cochains MRScout.Scalar

variable {R U M : Type} [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup M]
    {π : R} {D : AddMonoid.End M}

structure Readings (π : R) (U : Type) [AddCommGroup U] [Module R U] (D : AddMonoid.End M) where
  value : ℕ → U →+ M
  zero : ∀ x, value 0 x = 0
  step : ∀ n x, value n (π • x) = D (value n x)
  down : ∀ n x, D (value (n+1) x) = value n x
  kernel : ∀ n x, value n x = 0 → x ∈ multiples π n U
  onto : ∀ n y, (D^n) y = 0 → ∃ x, value n x = y

namespace Readings
variable (r : Readings π U D)

theorem lower (n m : ℕ) (x : U) : (D^m) (r.value (n+m) x) = r.value n x := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih => rw [pow_succ,end_mul,← Nat.add_assoc,r.down,ih]

theorem killed (n : ℕ) (x : U) : (D^n) (r.value n x) = 0 := by
  simpa only [Nat.zero_add,r.zero] using r.lower 0 n x

theorem congr (n : ℕ) (x y : U) :
    r.value n x = r.value n y ↔ x - y ∈ multiples π n U := by
  rw [← sub_eq_zero,← map_sub]
  constructor
  · exact r.kernel _ _
  rintro ⟨w,e⟩
  have h (m : ℕ) : r.value n (π^m • w) = (D^m) (r.value n w) := by
    induction m with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ m ih => rw [pow_succ' π,mul_smul,r.step,ih,pow_succ' D,end_mul]
  rw [e,h,r.killed]

def cut (n : ℕ) : U →+ level D n :=
  (r.value n).codRestrict _ (r.killed n)

theorem surjective (n : ℕ) : Function.Surjective (r.cut n) := by
  intro y
  obtain ⟨x,e⟩ := r.onto n y y.property
  exact ⟨x,Subtype.ext e⟩

theorem transition (n m : ℕ) (x : U) :
    level.reduce D n m (r.cut (n+m) x) = r.cut n x := Subtype.ext (r.lower n m x)

theorem nearby {n d : ℕ} (bound : d+2 ≤ n) {x y : U}
    (e : (D^d) (r.value n x) = (D^d) (r.value n y)) :
    x - y ∈ multiples π 2 U := by
  apply weaken π (by omega : 2 ≤ n-d)
  apply (r.congr _ _ _).mp
  have eq : n-d+d = n := by omega
  have a := r.lower (n-d) d x
  have b := r.lower (n-d) d y
  rw [eq] at a b
  exact a.symm.trans (e.trans b)

variable {ι G : Type} [DecidableEq ι] [Group G] [TopologicalSpace G]
    {z : ι} {J : Finset ι} {ρ : DiscreteAction G M}
    {F : Facets π z J G U}

def Compatible (F : Facets π z J G U) (ρ : DiscreteAction G M) :=
  ∀ g n x, ρ.act g (r.value n x) =
    r.value n (factor π (F.a g) (insert z J) (z::J.toList) • F.base g x)

variable {p t : ℕ} [Fact p.Prime] [Module (Coeff.O p t) U]
    {A : Facets (Coeff.pi p t) z J G U}
    (q : Readings (Coeff.pi p t) U D) (L : ρ.stable D)

def projection (e : q.Compatible A ρ) : Projection A L where
  hi := q.cut (1+(#J+1))
  step := q.step _
  upper g x := Subtype.ext (e g _ x)

theorem first (e : q.Compatible A ρ) (x : U) :
    (q.projection L e).red x = q.cut 1 x := q.transition _ _ _

end Readings
end QACorner
#print axioms QACorner.Readings.congr
#print axioms QACorner.Readings.surjective
#print axioms QACorner.Readings.nearby
#print axioms QACorner.Readings.projection
#print axioms QACorner.Readings.first
