import MRField.CarryReturn

/-! # One punctured array after returning from the changed lattice -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4600
namespace MRField.ChangeLattice
open Orbit QAInterp MRChecks.Raw MRChecks.Power MRChecks.Interpolation Finset SAV
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p t m l M d n b : ℕ} [hp : Fact p.Prime]
    {T V W : Type} [AddCommGroup T] [AddCommGroup V] [AddCommGroup W]
    [Module (Coeff.O p t) T] [Module (Coeff.O p t) V] [Module (Coeff.O p t) W]
local notation "π" => Coeff.pi p t
local notation "R" => Coeff.O p t
variable {F : Grid k p m t l M} {u v : Fin l → Fin M}
  {σ : Indices p t →* Indices p t}
  {ρ : GK k →* Module.End (Coeff.O p t) T}
  {η : GK k →* Module.End (Coeff.O p t) V}
  {L : Submodule (Coeff.O p t) (GK k → T)} {L' : Submodule (Coeff.O p t) (GK k → V)}
  {I : Set (GK k)} {τ : Fin l → Fin M → GK k} {list : Fin d → GK k}
  {x : Finset (Fin l) → GK k → T} {H : Finset (Fin l)}
  (f : T →ₗ[Coeff.O p t] V)

variable (i : T →ₗ[Coeff.O p t] W) (j : V →ₗ[Coeff.O p t] W)

theorem return_puncture (factor : ∀ y, j (f y) = i (π^b • y))
    (reflect : ∀ a y, i y ∈ multiples π a W → y ∈ multiples π a T)
    (act : ∀ g y, f (ρ g y) = η g (f y))
    (local_map : ∀ z ∈ L, (fun g => f (z g)) ∈ L')
    (reg : regular π V) (detect : Detects π η L' I list)
    (prec : #H ≤ n) (mono : ∀ S ⊂ H, Mono π τ list u v S x n)
    (good : ∀ S ⊂ H, Good F u v σ ρ L I τ x S) (c : T) :
    ∃ Y : GK k → Finset (Fin l) → T, (∀ g, Y g H = 0) ∧
      (∀ g, ∀ S ⊂ H, eval π (Y g) S = shifted F u v σ ρ (fun A => π^b • x A) c S g) ∧
      ∀ S ⊂ H, Cross F u v σ ρ S (π^b • x S) := by
  let z := shifted F u v σ ρ (fun A => π^b • x A) c
  have h (S : Finset (Fin l)) : ∃ y : GK k → T,
      (S = H → y = 0) ∧ (S ⊂ H → diff z ∅ S = π^#S • y) := by
    by_cases hs : S ⊂ H
    · obtain ⟨le,ne⟩ := Finset.ssubset_iff_subset_ne.mp hs
      obtain ⟨y,hy⟩ := return_shifted f i j factor reflect act local_map reg detect
        ((card_le_card le).trans prec) (mono S hs)
        (fun U hu => good U (Finset.ssubset_of_subset_of_ssubset hu hs)) c
      exact ⟨y,fun he => (ne he).elim,fun _ => hy⟩
    exact ⟨0,fun _ => rfl,fun he => (hs he).elim⟩
  choose Y top hy using h
  refine ⟨fun g S => Y S g,fun g => congrFun (top H rfl) g,?_,?_⟩
  · intro g S hs
    have he : eval π Y S = z S := by
      have e := reconstruct z ∅ S (by simp)
      rw [empty_union] at e
      rw [← e]
      exact sum_congr rfl fun A ha => (hy A
        (Finset.ssubset_of_subset_of_ssubset (mem_powerset.mp ha) hs)).symm
    simpa only [eval,Finset.sum_apply,Pi.smul_apply] using congrFun he g
  intro S hS g g'
  simp only [Pi.smul_apply,(good S hS).1 g g',smul_add,map_smul]

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.return_puncture
