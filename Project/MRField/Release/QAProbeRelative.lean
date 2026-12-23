import MRField.Release.QAInterpScaledMarks
import MRField.Release.QAInterpWorkingTable

/-! Precision after mapping the chosen integral lattice to a common ambient
constituent. Only the relative position of the two working lattices costs digits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
namespace QAProbe.Native.Relative
open QAInterp MRField MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open MRChecks.Action Finset SAV
open scoped Classical

section
variable {R T V P : Type} [CommRing R] [AddCommGroup T] [Module R T]
    [AddCommGroup V] [Module R V] [AddCommGroup P] [Module R P]
    {π : R} {n q h e : ℕ}

theorem digits (reg : regular π V) (f : T →ₗ[R] V) (inc : P →ₗ[R] V)
    (inj : Function.Injective inc) (inside : ∀ z : T, π^e • f z ∈ LinearMap.range inc)
    (cost : h + (q+e) ≤ n) {x : T} (hx : x ∈ multiples π n T)
    {y : P} (eq : f x = π^h • inc y) :
    y ∈ multiples π q P := by
  obtain ⟨z,hz⟩ := weaken π cost hx
  obtain ⟨w,hw⟩ := inside z
  refine ⟨w,inj (reg h ?_)⟩
  dsimp only
  rw [← eq,hz,map_smul,map_smul,hw,pow_add π,pow_add π,mul_smul,mul_smul]

theorem raise (f : T →ₗ[R] V) (inc : P →ₗ[R] V)
    (inside : ∀ z : T, π^e • f z ∈ LinearMap.range inc)
    (le : e ≤ n) (z : T) : π^n • f z ∈ LinearMap.range inc := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm,pow_add,mul_smul]
  exact Submodule.smul_mem _ _ (inside z)

end
variable {k : Type} [Field k] [NumberField k] {p m t l M h e n q : ℕ} [hp : Fact p.Prime]
    {F : Grid k p m t l M} {u v : Fin l → Fin M} {b : Bool}
    {U V P : Type} [AddCommGroup U] [Module (Coeff.O p t) U]
    [AddCommGroup V] [Module (Coeff.O p t) V] [AddCommGroup P] [Module (Coeff.O p t) P]
    {ρ : GK k →* Module.End (Coeff.O p t) U}
    {x : Finset (Fin l) → GK k → U} {c : U}
    {j : Fin l} {J : Finset (Fin l)}
    {C : Cut F u v b ρ x c j J}
    {f : U →ₗ[Coeff.O p t] V} {inc : P →ₗ[Coeff.O p t] V}
    {Z : QACorner.Facets (Coeff.pi p t) j J (GK k) P}
    {i : Fin l} {a : Fin M} {τ : GK k} {w : Dig (Coeff.pi p t) n U}
    (reg : regular (Coeff.pi p t) V)
    (inj : Function.Injective inc)
    (inside : ∀ z : U, Coeff.pi p t ^ e • f z ∈ LinearMap.range inc)
    (coeff : ∀ H ⊆ insert j J, f (C.raw τ H) = Coeff.pi p t ^ h • inc (Z.raw τ H))
    (mark : C.Marked i a τ w)
local notation "π" => Coeff.pi p t
local notation "D" => insert j J
include reg inj inside coeff mark

theorem high (depth : recordingDepth l e ≤ n) (scale : h ≤ 2*e)
    (H : Finset (Fin l)) (hh : H ⊂ D) (ne : H.Nonempty) (other : H ≠ {i}) :
    Z.raw τ H ∈ multiples π (l+3) P := by
  have le : #H ≤ l := by simpa using card_le_univ H
  have cost := (recorded_budget scale le).trans (Nat.succ_le_succ depth)
  exact digits reg f inc inj inside (le_refl _)
    (mark.high H hh cost ne other) (coeff H (Finset.ssubset_iff_subset_ne.mp hh).1)

theorem normalized (depth : recordingDepth l e ≤ n) (scale : h ≤ 2*e)
    (norm : c = multiplier p t b • representative (truncate (shiftDepth e) w))
    (H : Finset (Fin l)) (hh : H ⊆ D) :
    Z.raw τ H ∈ multiples π 1 P := by
  by_cases he : H = D
  · rw [he,Z.missing]
    exact Submodule.zero_mem _
  have proper := Finset.ssubset_iff_subset_ne.mpr ⟨hh,he⟩
  by_cases small : #H ≤ 1
  · have cost : h+(1+e) ≤ shiftDepth e := by unfold shiftDepth; omega
    exact digits reg f inc inj inside cost
      (mark.normalized ((shift_available l e).trans depth) norm H proper small) (coeff H hh)
  have pos := Finset.card_pos.mp (show 0 < #H by omega)
  have other : H ≠ {i} := fun he => small (by simp [he])
  exact weaken π (by omega : 1 ≤ l+3) (high reg inj inside coeff mark depth scale H proper pos other)

end QAProbe.Native.Relative
#print axioms QAProbe.Native.Relative.digits
#print axioms QAProbe.Native.Relative.raise
#print axioms QAProbe.Native.Relative.high
#print axioms QAProbe.Native.Relative.normalized
