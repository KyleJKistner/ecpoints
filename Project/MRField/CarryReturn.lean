import MRField.CarryTests

/-! # Return the divided differences to any saturated constituent with a uniform loss -/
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

private theorem diff_map {G ι O X Y : Type} [DecidableEq ι] [CommRing O]
    [AddCommGroup X] [Module O X] [AddCommGroup Y] [Module O Y]
    (j : X →ₗ[O] Y) (a : O) (z : Finset ι → G → X) (D : Finset ι) (g : G) :
    j (diff (fun S g => a • z S g) ∅ D g) =
      diff (fun S g => a • j (z S g)) ∅ D g := by
  simp only [diff,Finset.sum_apply,Pi.smul_apply,map_sum,map_zsmul,map_smul]

variable (i : T →ₗ[Coeff.O p t] W) (j : V →ₗ[Coeff.O p t] W)

omit [NumberField k] in
theorem return_integral (factor : ∀ y, j (f y) = i (π^b • y))
    (reflect : ∀ a y, i y ∈ multiples π a W → y ∈ multiples π a T)
    (hy : diff (fun S g => π • f (x S g)) ∅ H ∈ multiples π (#H) (GK k → V)) :
    diff (fun S => π • (π^b • x S)) ∅ H ∈ multiples π (#H) (GK k → T) := by
  refine (pi_mem π).mpr fun g => reflect _ _ ?_
  have eq := diff_map j π (fun S g => f (x S g)) H g
  simp only [factor] at eq
  have e := (diff_map i π (fun S g => π^b • x S g) H g).trans eq.symm
  obtain ⟨y,he⟩ := (pi_mem π).mp hy g
  refine ⟨j y,?_⟩
  exact e.trans ((congrArg j he).trans (map_smul j _ _))

theorem return_shifted (factor : ∀ y, j (f y) = i (π^b • y))
    (reflect : ∀ a y, i y ∈ multiples π a W → y ∈ multiples π a T)
    (act : ∀ g y, f (ρ g y) = η g (f y))
    (local_map : ∀ z ∈ L, (fun g => f (z g)) ∈ L')
    (reg : regular π V) (detect : Detects π η L' I list)
    (prec : #H ≤ n) (mono : Mono π τ list u v H x n)
    (good : ∀ S ⊆ H, Good F u v σ ρ L I τ x S) (c : T) :
    diff (shifted F u v σ ρ (fun S => π^b • x S) c) ∅ H ∈ multiples π (#H) (GK k → T) :=
  shift_integral F u v σ ρ (fun S => π^b • x S) c ∅ H (by simp)
    (return_integral f i j factor reflect (carry_integral f act local_map reg detect prec mono good))

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.return_shifted
