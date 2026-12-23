import MRField.PeakMap

/-! A witness not divisible by an arbitrary power already ensures
a witness not divisible by the first power. Consequently every peak
division of the scored lattice saves the entire witness exponent. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace QAProbe.Ledger
open MRChecks.Power MRField.FinitePair
variable {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {π : R} {d s b e : ℕ}
    {Q : Submodule R V} {f : V →ₗ[R] W}

theorem live_first (live : ∃ z, z ∉ multiples π e V) : ∃ z, z ∉ multiples π 1 V := by
  by_contra! all
  have every (n : ℕ) (x : V) : x ∈ multiples π n V := by
    induction n generalizing x with
    | zero => exact ⟨x,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy⟩ := ih x
      obtain ⟨z,hz⟩ := all y
      refine ⟨z,?_⟩
      change x = π^(n+1) • z
      rw [hy,hz,pow_add,mul_smul]
  obtain ⟨z,hz⟩ := live
  exact hz (every e z)

theorem sharp (reg : regular π V) (inc : W →ₗ[R] V)
    (scale : ∀ x, inc (f x) = π^b • x)
    (floor : multiples π s V ≤ Q) (live : ∃ z, z ∉ multiples π e V)
    (Z : Peak Q f π d) : Z.h ≤ b+s := by
  obtain ⟨z,hz⟩ := live_first live
  by_contra! bad
  have mem : f (π^s • z) ∈ multiples π (b+s+1) W :=
    weaken π bad ⟨_,(Z.eq ⟨π^s • z,floor ⟨z,rfl⟩⟩).symm⟩
  obtain ⟨y,hy⟩ := mem
  have eq := congrArg inc hy
  change inc (f (π^s • z)) = inc (π^(b+s+1) • y) at eq
  rw [scale,map_smul,← mul_smul,← pow_add,pow_add π (b+s),mul_smul] at eq
  exact hz ⟨_,reg (b+s) eq⟩

theorem room (reg : regular π V) (inc : W →ₗ[R] V)
    (scale : ∀ x, inc (f x) = π^b • x)
    (floor : multiples π s V ≤ Q) (live : ∃ z, z ∉ multiples π e V)
    (Z : Peak Q f π d) {q B : ℕ} (budget : b+s+(B+1) ≤ q) :
    Z.h+1 ≤ q := by
  have h := sharp reg inc scale floor live Z
  omega

end QAProbe.Ledger
#print axioms QAProbe.Ledger.live_first
#print axioms QAProbe.Ledger.sharp
#print axioms QAProbe.Ledger.room
