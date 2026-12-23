import MRField.DigitSilence

/-! # Reduction of the saturated local conditions and untwisted equations -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500
namespace MRField.ChangeLattice
open Ambient Orbit Isogeny QAInterp MRChecks.Power SAV
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t b : ℕ} [Fact p.Prime] (N : Candidates A p t b)
local notation "ϖ" => Coeff.pi p t
local notation "R" => Coeff.O p t
local notation "M" => Trace A p t
local notation "Δ" => delta p t (Geom A)
local notation "Y" => Points p t (Geom A)
open OAI.NumberTheory.Transcendence.Arith.Local
local notation "P" => carrier N
variable {φ : GK k →* Indices p t} (hc : IsLocallyConstant φ)
local notation "W" => Change.model A φ hc

variable {V : Type} (places : V → Set (GK k)) (ψ : V → GK k → Indices p t)
    (I : Set (GK k))

def forget : (GK k → P) →ₗ[R] (GK k → M) :=
  LinearMap.pi fun g => (P).subtype.comp (LinearMap.proj g)

def tests : Submodule R (GK k → P) :=
  (conditions A places ψ).comap (forget N)

def reductions := QAInterp.residual (T := ↥(carrier N)) ϖ (representation N) (tests N places ψ) I

theorem digit_eq (x y : P) :
    digit N x = digit N y ↔ (Submodule.Quotient.mk x : Dig ϖ 1 P) = Submodule.Quotient.mk y := by
  rw [Submodule.Quotient.eq,← digit_zero,map_sub,sub_eq_zero]

private theorem crossed_of_zero {T : Type} [AddCommGroup T] (x y z : T)
    (h : x + (y - z) = 0) : z = y + x := by
  rw [← add_sub_assoc,sub_eq_zero,add_comm] at h
  exact h.symm

theorem testing (a : reductions N places ψ I) :
    ∃ y : GK k → P, QAInterp.reduce (T := ↥(carrier N)) ϖ y = a.val ∧ forget N y ∈ conditions A places ψ ∧
      (neutral N).action.crossed (digit N ∘ y) ∧ ∀ g ∈ I, digit N (y g) = 0 := by
  obtain ⟨x,⟨⟨hl,hi⟩,he⟩,eq⟩ := Submodule.mem_map.mp a.prop
  obtain ⟨y,⟨m,hy⟩,w,hw,hyx⟩ := Submodule.mem_sup.mp hl
  have ly : forget N y ∈ conditions A places ψ := by
    apply conditions_sat A places ψ
    exact ⟨m,by rw [← map_smul];exact hy⟩
  have xy (g : GK k) : digit N (x g) = digit N (y g) := by
    rw [← hyx,Pi.add_apply,map_add,(digit_zero N _).mpr ((pi_mem _).mp hw g),add_zero]
  refine ⟨y,?_,ly,⟨?_,?_⟩,?_⟩
  · rw [← eq]
    exact funext fun g => (digit_eq N _ _).mp (xy g).symm
  · exact (ly (b+1)).1.comp N.q
  · intro g h
    have heq : representation N g (x h) + (x g - x (g*h)) ∈ multiples ϖ 1 P :=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp he g) h
    have hz := (digit_zero N _).mpr heq
    rw [map_add,map_sub (digit N) (x g) (x (g*h)),digit_action,xy,xy,xy] at hz
    exact crossed_of_zero (T := N.Space) _ _ _ hz
  intro g hg
  rw [← xy]
  exact (digit_zero N _).mpr ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hi g) hg)

theorem test_boundary {y : GK k → P} (hy : forget N y ∈ conditions A places ψ)
    (i : V) (agree : ∀ g ∈ places i, φ g = ψ i g) :
    ∃ w : Y, ∀ g ∈ places i, (y g).val.val (b+1) = (W).boundary w g := by
  obtain ⟨w,hw⟩ := (hy (b+1)).2 i
  refine ⟨w,fun g hg => ?_⟩
  have e := hw g hg
  rw [← agree g hg,scalar_smul] at e
  exact e

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.testing
#print axioms MRField.ChangeLattice.test_boundary
