import MRField.FinitePair

/-! # Taking the maximal common power on the scored second lattice -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.FinitePair
open MRChecks MRChecks.Power
open scoped Classical
variable {R N W : Type} [CommRing R] [AddCommGroup N] [Module R N]
    [AddCommGroup W] [Module R W] {π : R} {d l b : ℕ}
    (Q : Submodule R N) (f : N →ₗ[R] W)

/-- The choice includes the divided map on the entire lattice. -/
structure Peak (π : R) (d : ℕ) where
  h : ℕ
  bound : h ≤ d
  divide : Q →ₗ[R] W
  eq : ∀ y : Q, π^h • divide y = f y.val
  hit : ∃ y, divide y ∉ multiples π 1 W

def common (π : R) (h : ℕ) := ∀ y : Q, f y.val ∈ multiples π h W

theorem peak_exists (reg : regular π W) (fails : ¬ common Q f π (d+1)) :
    Nonempty (Peak Q f π d) := by
  have some : ∃ h, ¬ common Q f π (h+1) := ⟨d,fails⟩
  let h := Nat.find some
  have ok : common Q f π h := by
    by_cases e : h = 0
    · rw [e]
      exact fun y => ⟨f y.val,by simp⟩
    have le := Nat.find_min some (show h-1 < Nat.find some by change h-1 < h; omega)
    rw [show h-1+1 = h by omega] at le
    exact not_not.mp le
  have get (y : Q) : ∃ w, f y.val = π^h • w := ok y
  choose a ha using get
  let u : Q →ₗ[R] W := {
    toFun := a
    map_add' := by
      intro x y
      apply reg h
      dsimp only
      rw [smul_add,← ha,← ha,← ha,Submodule.coe_add,map_add]
    map_smul' := by
      intro c x
      apply reg h
      change π^h • a (c • x) = π^h • (c • a x)
      rw [smul_comm (π^h),← ha,← ha,Submodule.coe_smul_of_tower,map_smul] }
  refine ⟨⟨h,Nat.find_min' some fails,u,fun y => (ha y).symm,?_⟩⟩
  by_contra! all
  apply Nat.find_spec some
  intro y
  obtain ⟨w,hw⟩ := all y
  refine ⟨w,?_⟩
  change f y.val = π^(h+1) • w
  rw [ha,show a y = _ from hw,pow_add,mul_smul]

theorem peak_at (reg : regular π N) (inc : W →ₗ[R] N) (inj : Function.Injective inc)
    (eq : ∀ z, inc (f z) = π^b • z) (floor : multiples π l N ≤ Q)
    {e : ℕ} {z : N} (nz : z ∉ multiples π (e+1) N) :
    Nonempty (Peak Q f π (b+l+e)) := by
  refine peak_exists Q f (fun n x y h => inj (reg n (by
    simpa only [map_smul] using congrArg inc h))) ?_
  intro h
  obtain ⟨w,hw⟩ := h ⟨π^l • z,floor ⟨z,rfl⟩⟩
  have E := congrArg inc hw
  change inc (f (π^l • z)) = inc (π^(b+l+e+1) • w) at E
  rw [eq,map_smul,← mul_smul,← pow_add,add_assoc (b+l) e 1,pow_add π (b+l),mul_smul] at E
  exact nz ⟨_,reg (b+l) E⟩

end MRField.FinitePair
#print axioms MRField.FinitePair.peak_exists
#print axioms MRField.FinitePair.peak_at
