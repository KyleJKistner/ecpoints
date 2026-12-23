import MRField.Release.QAProbeDigits

/-! Arbitrary-depth cancellation at a selected inertia mark. Equal
values on parallel edges need only be known at finite precision. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace QAProbe
open MRField MRField.Orbit QAInterp
open MRChecks.Power MRChecks.Raw Finset
open scoped Classical
variable {p t n : ℕ} [Fact p.Prime] {M V ι : Type}
  [AddCommGroup M] [AddCommGroup V] [DecidableEq ι]

theorem unscale_high {r : ℕ} {x : Tate p t M}
    (hx : x ∈ multiples (Coeff.pi p t) (r+n) (Tate p t M)) :
    unscale r x ∈ multiples (Coeff.pi p t) n (Tate p t M) := by
  obtain ⟨y,rfl⟩ := hx
  rw [pow_add (Coeff.pi p t) r n,mul_smul,unscale_mul]
  exact ⟨y,rfl⟩

variable (X : Finset ι → Tate p t M) (H : Finset ι)

theorem divided_high
    (h : ∀ S ⊆ H, X S ∈ multiples (Coeff.pi p t) (#H+n) (Tate p t M)) :
    divided X H ∈ multiples (Coeff.pi p t) n (Tate p t M) := by
  apply unscale_high
  apply preserves
  intro S hs
  rw [empty_union]
  exact h S hs

theorem divided_cancel (j : ι) (hj : j ∈ H)
    (h : ∀ S ⊆ H.erase j, X (insert j S) - X S ∈
      multiples (Coeff.pi p t) (#H+n) (Tate p t M)) :
    divided X H ∈ multiples (Coeff.pi p t) n (Tate p t M) := by
  apply unscale_high
  have e := step X ∅ (H.erase j) j (notMem_erase _ _)
  rw [insert_erase hj] at e
  rw [e]
  simp only [diff,insert_union,empty_union,← sum_sub_distrib]
  apply Submodule.sum_mem
  intro S hs
  have hh := (multiples _ _ _).toAddSubgroup.zsmul_mem (h S (mem_powerset.mp hs))
    ((-1 : ℤ)^(#(H.erase j)-#S))
  rw [smul_sub] at hh
  exact hh

/-- At a normalized direction i, normalization is needed only at
the anchor and singleton vertices. The other terms cancel in pairs. -/
theorem Digit.on_edges (D : Digit p t M V) (i : ι)
    (hi : ∀ S ⊆ H, S ⊆ {i} →
      X S ∈ multiples (Coeff.pi p t) (D.depth+1) (Tate p t M))
    (he : ∀ j ∈ H, j ≠ i → ∀ S ⊆ H.erase j,
      X (insert j S) - X S ∈ multiples (Coeff.pi p t) (#H+D.depth) (Tate p t M)) :
    D.read (divided X H) = 0 := by
  apply D.vanish
  by_cases hh : H ⊆ {i}
  · have hle : #H ≤ 1 := by simpa using card_le_card hh
    exact divided_high X H fun S hs => weaken _ (by omega : #H+D.depth ≤ D.depth+1)
      (hi S hs (hs.trans hh))
  obtain ⟨j,hj,ne⟩ := Finset.not_subset.mp hh
  exact divided_cancel X H j hj (he j hj (fun e => ne (mem_singleton.mpr e)))

end QAProbe
#print axioms QAProbe.unscale_high
#print axioms QAProbe.divided_high
#print axioms QAProbe.divided_cancel
#print axioms QAProbe.Digit.on_edges
