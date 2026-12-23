import MRField.Release.QAInterpPanelMark

/-! The signed inertia model still gives the exact required digits
after an arbitrary permitted change of lattice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace QAInterp.Cut
open MRField MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open MRChecks.Action Finset SAV Filter
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p m t l M h e n q : ℕ} [hp : Fact p.Prime]
    {F : Grid k p m t l M} {u v : Fin l → Fin M} {b : Bool}
    {V P : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup P] [Module (Coeff.O p t) P]
    {ρ : GK k →* Module.End (Coeff.O p t) V}
    {x : Finset (Fin l) → GK k → V} {c : V}
    {j : Fin l} {J : Finset (Fin l)}
    {C : Cut F u v b ρ x c j J}
    {inc : P →ₗ[Coeff.O p t] V}
    {ρ' : GK k →* Module.End (Coeff.O p t) P}
local notation "π" => Coeff.pi p t
local notation "σ" => actSign p t b
local notation "D" => insert j J
local notation "X" => shifted F u v σ ρ x c

namespace Realizes
variable {Z : QACorner.Facets (Coeff.pi p t) j J (GK k) P}
    (R : C.Realizes inc ρ' h Z) {i : Fin l} {a : Fin M} {τ : GK k}
    {w : Dig (Coeff.pi p t) n V}
    (mark : C.Marked i a τ w)
    (inj : Function.Injective inc) (inside : ∀ z : V, Coeff.pi p t ^ e • z ∈ LinearMap.range inc)
local notation "γ" => actSign p t b (generator (p^(t+1)))
local notation "r" => representative w - digit γ • c
include R mark inj inside

theorem mark_digits (H : Finset (Fin l)) (hh : H ⊂ D)
    (cost : #H + (h+(q+e)) ≤ n+1) {y : P}
    (model : markModel u v i a π r H = π^h • inc y) :
    Z.raw τ H - y ∈ multiples π q P := by
  refine scaled_digits C.reg LinearMap.id inc inj inside (le_refl (h+(q+e)))
    (mark.approx H hh cost) ?_
  rw [LinearMap.id_apply,model,R.coeff _ _ (Finset.ssubset_iff_subset_ne.mp hh).1,
    map_sub,smul_sub]

theorem mark_high (depth : recordingDepth l e ≤ n) (scale : h ≤ 2*e)
    (H : Finset (Fin l)) (hh : H ⊂ D) (ne : H.Nonempty) (other : H ≠ {i}) :
    Z.raw τ H ∈ multiples π (l+3) P := by
  have le : #H ≤ l := by simpa using card_le_univ H
  have cost := (recorded_budget scale le).trans (Nat.succ_le_succ depth)
  have hz := R.mark_digits mark inj inside H hh cost (y := 0)
    (by rw [model_high _ _ _ _ _ _ _ ne other,map_zero,smul_zero])
  rwa [sub_zero] at hz

theorem mark_normalized (depth : recordingDepth l e ≤ n) (scale : h ≤ 2*e)
    (norm : c = multiplier p t b • representative (truncate (shiftDepth e) w))
    (H : Finset (Fin l)) (hh : H ⊆ D) :
    Z.raw τ H ∈ multiples π 1 P := by
  by_cases he : H = D
  · rw [he,Z.missing]
    exact Submodule.zero_mem _
  have proper := Finset.ssubset_iff_subset_ne.mpr ⟨hh,he⟩
  by_cases small : #H ≤ 1
  · have cost : h+(1+e) ≤ shiftDepth e := by unfold shiftDepth; omega
    exact scaled_digits C.reg LinearMap.id inc inj inside cost
      (mark.normalized ((shift_available l e).trans depth) norm H proper small)
      (R.coeff τ H hh)
  have pos := Finset.card_pos.mp (show 0 < #H by omega)
  have other : H ≠ {i} := fun he => small (by simp [he])
  exact weaken π (by omega : 1 ≤ l+3)
    (R.mark_high mark inj inside depth scale H proper pos other)

end Realizes
end QAInterp.Cut
#print axioms QAInterp.Cut.Realizes.mark_digits
#print axioms QAInterp.Cut.Realizes.mark_high
#print axioms QAInterp.Cut.Realizes.mark_normalized
