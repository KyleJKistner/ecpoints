import MRField.Release.QAInterpShifts

/-! Loss of digits under divided differences, integral projections,
changes of lattice and scaling. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace QAInterp
open MRChecks.Power MRChecks.Raw Finset
open scoped Classical

variable {R T U P : Type} [CommRing R] [AddCommGroup T] [Module R T]
    [AddCommGroup U] [Module R U] [AddCommGroup P] [Module R P]
    {π : R} {n q h a e : ℕ}

theorem drop_digits (reg : regular π T) (cost : a + q ≤ n) {x : T}
    (h : π^a • x ∈ multiples π n T) : x ∈ multiples π q T := by
  obtain ⟨y,hy⟩ := weaken π cost h
  exact ⟨y,reg a (by dsimp only; rw [hy,pow_add,mul_smul])⟩

theorem map_digits (f : T →ₗ[R] U) {x : T} (hx : x ∈ multiples π n T) :
    f x ∈ multiples π n U := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨f u,map_smul _ _ _⟩

/-- The target lattice P may be given by any injection into U.
The last hypothesis is an equality after projection, before scaling. -/
theorem scaled_digits (reg : regular π U) (f : T →ₗ[R] U) (inc : P →ₗ[R] U)
    (hinj : Function.Injective inc) (inside : ∀ z : U, π^e • z ∈ LinearMap.range inc)
    (cost : h + (q+e) ≤ n) {x : T} (hx : x ∈ multiples π n T)
    {y : P} (eq : f x = π^h • inc y) :
    y ∈ multiples π q P := by
  have digit : π^h • inc y ∈ multiples π n U := eq ▸ map_digits f hx
  obtain ⟨u,hu⟩ := drop_digits reg cost digit
  obtain ⟨v,hv⟩ := inside u
  exact ⟨v,hinj (by rw [map_smul,hv,hu,pow_add,mul_smul])⟩

variable {ι : Type} [DecidableEq ι] (X : Finset ι → T) (B H : Finset ι)

/-- The coefficient estimate includes an arbitrary base. -/
theorem diff_digits (reg : regular π T) (cost : #H + q ≤ n)
    (high : ∀ S ⊆ H, X (B ∪ S) ∈ multiples π n T)
    {y : T} (eq : diff X B H = π^#H • y) : y ∈ multiples π q T :=
  drop_digits reg cost (eq ▸ preserves X B H (multiples π n T) high)

/-- A coordinate switch that makes no difference to the recorded
value is enough for the full precision, before division. -/
theorem switch_digits (reg : regular π T) (cost : #H + q ≤ n)
    (j : ι) (hj : j ∈ H)
    (same : ∀ S ⊆ H.erase j, X (B ∪ insert j S) - X (B ∪ S) ∈ multiples π n T)
    {y : T} (eq : diff X B H = π^#H • y) : y ∈ multiples π q T := by
  apply drop_digits reg cost
  rw [← eq]
  have e := step X B (H.erase j) j (notMem_erase _ _)
  rw [insert_erase hj] at e
  rw [e]
  simp only [diff,insert_union,← union_insert,← sum_sub_distrib,← smul_sub]
  exact Submodule.sum_mem _ fun S hs =>
    (multiples π n T).toAddSubgroup.zsmul_mem (same S (mem_powerset.mp hs)) _

/-- The paper records this many digits with k varying directions
and a lattice loss at most e. -/
def recordingDepth (k e : ℕ) := 4*k + 10*e + 20

def shiftDepth (e : ℕ) := 3*e+3

theorem recorded_budget {k : ℕ} (hh : h ≤ 2*e) (hk : a ≤ k) :
    a + (h + ((k+3)+e)) ≤ recordingDepth k e + 1 := by
  unfold recordingDepth
  omega

theorem shift_budget (hh : h ≤ 2*e) : 1 + (h + (1+e)) ≤ shiftDepth e + 1 := by
  unfold shiftDepth
  omega

theorem shift_available (k e : ℕ) : shiftDepth e ≤ recordingDepth k e := by
  unfold shiftDepth recordingDepth
  omega

end QAInterp
#print axioms QAInterp.scaled_digits
#print axioms QAInterp.diff_digits
#print axioms QAInterp.switch_digits
#print axioms QAInterp.recorded_budget
#print axioms QAInterp.shift_budget
