import MRField.Release.QADualityTrace

/-!
# The action on the actual trace inverse limit

A single effective primary endomorphism induces an integral linear
endomorphism of QAInterp.Trace. It commutes with the untwisted action
and preserves common local boundaries with arbitrary prescribed rotations.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 7800
namespace QADuality
open MRField Orbit SAV QAInterp MRChecks.Power MRScout.Lattice
open scoped Classical
variable {k : Type} [Field k] (A : SAV.AbVar k) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => GK k
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Change.fibre A p a k
local notation "X" => Tors A p a k
local notation "D" => Change.D A p a k
local notation "E" => param A p a k
local notation "R" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ρ" => QAInterp.rep (pointAction A k) p a
local notation "γ" => untwisted (pointAction A k) p a


namespace Effective
open QADuality.Trace
variable {A} {u v : AddMonoid.End (Tors A p a k)} (h : Effective A u)

private def liftTower {M : Type} [AddCommGroup M]
    (f : Tate p a M → ℕ → Points p a M)
    (h₀ : ∀ x, f x 0 = 0) (step : ∀ x n, delta p a M (f x (n+1)) = f x n)
    (realize : ∀ n, ∃ U : AddMonoid.End (Points p a M), Commute U (delta p a M) ∧
      ∀ x, f x n = U (x.val n)) : Module.End R (Tate p a M) where
  toFun x := ⟨f x,h₀ x,fun n => (pi_smul _).trans (step x n)⟩
  map_add' x y := by
    apply Subtype.ext
    funext n
    obtain ⟨U,_,e⟩ := realize n
    change f (x+y) n = f x n + f y n
    rw [e,e,e]
    exact map_add U _ _
  map_smul' c x := by
    apply Subtype.ext
    funext n
    obtain ⟨U,hU,e⟩ := realize n
    change f (c • x) n = c • f x n
    rw [e,e]
    exact scalar_of_delta hU c (x.val n)

include h in
theorem tate_step (x : Y) (n : ℕ) :
    D (u (digitAt A x (n+1))).val = (u (digitAt A x n)).val := by
  exact congrArg Subtype.val ((DFunLike.congr_fun h.comm.symm.eq
    (digitAt A x (n+1))).trans (congrArg u (digit_step A x n)))

/-- The action on towers uses only the finite-torsion values. -/
def tate : Module.End R Y :=
  liftTower (M := Geom A) (fun x n => (u (digitAt A x n)).val)
    (fun x => by
      have e : digitAt A x 0 = 0 := Subtype.ext x.prop.1
      rw [e,map_zero]
      rfl)
    (h.tate_step)
    (fun n => by
      obtain ⟨U,hU,e⟩ := h.approx n
      have hu : Preserves A (1 : G →* Indices p a) (IsLocallyConstant.const _) U := hU _ _
      exact ⟨U,hu.comm,fun x => e _ (digit_killed A x n)⟩)

theorem tate_digit (x : Y) (n : ℕ) :
    digitAt A (h.tate x) n = u (digitAt A x n) := rfl

theorem tate_approx (n : ℕ) :
    ∃ U : AddMonoid.End V, U ∈ simultaneous A p a k ∧ ∀ x : Y, (h.tate x).val n = U (x.val n) := by
  obtain ⟨U,hU,e⟩ := h.approx n
  exact ⟨U,hU,fun x => e _ (digit_killed A x n)⟩

theorem tate_galois (g : G) (x : Y) : h.tate (ρ g x) = ρ g (h.tate x) := by
  apply Subtype.ext
  funext n
  obtain ⟨U,hU,e⟩ := h.tate_approx n
  change (h.tate (ρ g x)).val n = γ g ((h.tate x).val n)
  rw [e,e]
  exact ambient_galois A hU g (x.val n)

theorem tate_square {l : ℕ} (sq : ∀ y, u (u y) = (E^l) (u y)) (x : Y) :
    h.tate (h.tate x) = ϖ^l • h.tate x := by
  apply Subtype.ext
  funext n
  exact congrArg Subtype.val ((sq (digitAt A x n)).trans (digit_pow A (h.tate x) n l).symm)

theorem tate_conditions {W : Type} {places : W → Set (GK k)}
    {ψ : W → GK k → Indices p a} {z : G → Y} (hz : z ∈ conditions A places ψ) :
    (fun g => h.tate (z g)) ∈ conditions A places ψ := by
  intro n
  obtain ⟨U,hU,e⟩ := h.tate_approx n
  simp only [e]
  refine ⟨(hz n).1.comp U,fun w => ?_⟩
  obtain ⟨y,hy⟩ := (hz n).2 w
  refine ⟨U y,fun g hg => ?_⟩
  rw [hy g hg,map_sub,ambient_scalar A hU,ambient_galois A hU]

end Effective
end QADuality
#print axioms QADuality.Effective.tate
#print axioms QADuality.Effective.tate_galois
#print axioms QADuality.Effective.tate_square
#print axioms QADuality.Effective.tate_conditions
