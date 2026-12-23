import MRField.Release.QAInterpInertiaModel

/-! Precision at a marked option of a constituent table. The reference
digit is specified in the original constituent lattice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace QAInterp.Cut
open MRField MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open Finset SAV
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p m t l M n q : ℕ} [hp : Fact p.Prime]
    {F : Grid k p m t l M} {u v : Fin l → Fin M} {b : Bool}
    {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    {ρ : GK k →* Module.End (Coeff.O p t) V}
    {x : Finset (Fin l) → GK k → V} {c : V}
    {j : Fin l} {J : Finset (Fin l)}
local notation "π" => Coeff.pi p t
local notation "σ" => actSign p t b
local notation "D" => insert j J
local notation "γ" => actSign p t b (generator (p^(t+1)))

structure Marked (_C : Cut F u v b ρ x c j J)
    (i : Fin l) (a : Fin M) (τ : GK k) (w : Dig (Coeff.pi p t) n V) : Prop where
  fixed : ρ τ c = c
  active : ∀ S ⊂ insert j J, vertex u v S i = a →
    rot F u v (actSign p t b) S τ = actSign p t b (generator (p^(t+1))) ∧
    Submodule.Quotient.mk (x S τ) = w
  omitted : ∀ S ⊂ insert j J, vertex u v S i ≠ a →
    rot F u v (actSign p t b) S τ = 1 ∧ x S τ = 0

namespace Marked
variable {C : Cut F u v b ρ x c j J} {i : Fin l} {a : Fin M} {τ : GK k}
    {w : Dig (Coeff.pi p t) n V}
    (mark : C.Marked i a τ w)
local notation "r" => representative w - digit γ • c
include mark

theorem close (S : Finset (Fin l)) (hs : S ⊂ D) :
    eval π (C.raw τ) S - eval π (markModel u v i a π r) S ∈ multiples π (n+1) V := by
  rw [C.read τ S hs,model_eval]
  change π • x S τ - scalar p t (rot F u v σ S τ) • ρ τ c + c -
    π • (if vertex u v S i = a then r else 0) ∈ _
  rw [mark.fixed]
  by_cases ha : vertex u v S i = a
  · obtain ⟨hγ,hw⟩ := mark.active S hs ha
    obtain ⟨y,hy⟩ := (Submodule.Quotient.eq _).mp (hw.trans (represented w).symm)
    refine ⟨y,?_⟩
    rw [hγ,ite_eq_left ha,← digit_eq,add_smul,one_smul,mul_smul,
      pow_succ' π,mul_smul,← hy,smul_sub,smul_sub]
    abel
  obtain ⟨hz,hx⟩ := mark.omitted S hs ha
  rw [hz,map_one,hx,smul_zero,one_smul,zero_sub,neg_add_cancel,ite_eq_right ha,smul_zero,sub_zero]
  exact Submodule.zero_mem _

theorem approx (H : Finset (Fin l)) (hh : H ⊂ D) (cost : #H + q ≤ n+1) :
    C.raw τ H - markModel u v i a π r H ∈ multiples π q V :=
  eval_digits C.reg _ _ H cost (fun S hs =>
    mark.close S (Finset.ssubset_of_subset_of_ssubset hs hh))

theorem high (H : Finset (Fin l)) (hh : H ⊂ D) (cost : #H + q ≤ n+1)
    (ne : H.Nonempty) (other : H ≠ {i}) :
    C.raw τ H ∈ multiples π q V := by
  have he := mark.approx H hh cost
  rwa [model_high _ _ _ _ _ _ _ ne other,sub_zero] at he

theorem normalized {q' : ℕ} (hq : q' ≤ n)
    (norm : c = multiplier p t b • representative (truncate q' w))
    (H : Finset (Fin l)) (hh : H ⊂ D) (ne : #H ≤ 1) :
    C.raw τ H ∈ multiples π q' V := by
  have hr : r ∈ multiples π q' V := by
    rw [norm,← mul_smul,digit_multiplier,one_smul]
    exact truncate_eq hq _ _ (represented w)
  have he := mark.approx H hh (by omega : #H + q' ≤ n+1)
  simpa only [sub_add_cancel] using Submodule.add_mem _ he (model_mem u v i a _ hr H)

end Marked
end QAInterp.Cut
#print axioms QAInterp.Cut.Marked.close
#print axioms QAInterp.Cut.Marked.approx
#print axioms QAInterp.Cut.Marked.high
#print axioms QAInterp.Cut.Marked.normalized
