import Bridge.ProcyclicTiltTreeMix

/-!
# Observable prefixes of conductor factors
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree
open Filter Finset
open scoped Topology Classical


open ECPoints.Drift
variable {Ω R : Type} [Fintype Ω] {m : ℕ}
    (f : Ω → Fin m → R) (H : ℕ → Ω → ℕ)

def slice (k : ℕ) (x : Ω) := univ.filter fun y => ∀ i : Fin m, i.val < k → f y i = f x i

theorem mem_slice {k : ℕ} {x y : Ω} :
    y ∈ slice f k x ↔ ∀ i : Fin m, i.val < k → f y i = f x i :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem slice_self (k : ℕ) (x : Ω) : x ∈ slice f k x :=
  (mem_slice f).mpr fun _ _ => rfl

theorem slice_same (k : ℕ) (x y : Ω) (hy : y ∈ slice f k x) :
    slice f k y = slice f k x := by
  ext z
  simp only [mem_slice]
  have e := (mem_slice f).mp hy
  exact ⟨fun h i hi => (h i hi).trans (e i hi),
    fun h i hi => (h i hi).trans (e i hi).symm⟩

theorem slice_next {k : ℕ} {x y z : Ω} (hy : y ∈ slice f k x)
    (hz : z ∈ slice f (k+1) y) : z ∈ slice f k x :=
  (mem_slice f).mpr fun i hi =>
    ((mem_slice f).mp hz i (Nat.lt_succ_of_lt hi)).trans ((mem_slice f).mp hy i hi)

theorem slice_zero (x : Ω) : slice f 0 x = univ := by
  ext
  simp [mem_slice]

def moving (i : Fin m) (x : Ω) := H (i.val+1) x ≠ H i.val x
def rises (i : Fin m) (x : Ω) := H (i.val+1) x = H i.val x + 1

def Known : Prop := ∀ k, k ≤ m → ∀ x y, y ∈ slice f k x → H k y = H k x

variable {r : Ω → ℕ} {good : Ω → Prop} {t : List ℚ}
    (known : Known f H) (i : Fin m) (x : Ω)

include known in
theorem gather {s : Finset Ω} {h : ℕ}
    (P : ℕ → Prop)
    (test : ∀ y, y ∈ s ↔ y ∈ slice f i.val x ∧ P (H (i.val+1) y))
    (state : ∀ y ∈ slice f i.val x, P (H (i.val+1) y) → H (i.val+1) y = h)
    (next : ∀ y, Exposure r good t (H (i.val+1) y) (slice f (i.val+1) y)) :
    Exposure r good t h s := by
  refine join (slice f (i.val+1)) (slice_self f _) (slice_same f _) s ?_ ?_
  · intro y hy z hz
    obtain ⟨h₁,h₂⟩ := (test y).mp hy
    exact (test z).mpr ⟨slice_next f h₁ hz, (known (i.val+1) i.isLt y z hz).symm ▸ h₂⟩
  · intro y hy
    obtain ⟨h₁,h₂⟩ := (test y).mp hy
    exact (state y h₁ h₂) ▸ next y

include known in
theorem resolve {s : Finset Ω} (h : ℕ) (hw : ∀ y, y ∈ s ↔ y ∈ slice f i.val x ∧
    moving H i y ∧ ¬ rises H i y)
    (delta : ∀ y, moving H i y → rises H i y ∨ H i.val y = H (i.val+1) y + 1)
    (eq : h = H i.val x - 1)
    (next : ∀ y, Exposure r good t (H (i.val+1) y) (slice f (i.val+1) y)) :
    Exposure r good t h s := by
  refine gather f H known i x (fun k => k ≠ H i.val x ∧ k ≠ H i.val x + 1) ?_ ?_ next
  · intro y
    rw [hw]
    refine and_congr_right fun hy => ?_
    rw [moving,rises,known i.val i.isLt.le x y hy]
  · intro y hy h₀
    rw [← known i.val i.isLt.le x y hy] at h₀ eq
    have a := (delta y h₀.1).resolve_left h₀.2
    omega

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.slice_next
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.slice_zero
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.gather

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.resolve
