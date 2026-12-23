import MRField.Release.QAInterpFaces

/-! # Transport a monochromatic box and its vertex data along a linear map -/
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

theorem carry_digit {a b : T}
    (eq : (Submodule.Quotient.mk a : Dig π n T) = Submodule.Quotient.mk b) :
    (Submodule.Quotient.mk (f a) : Dig π n V) = Submodule.Quotient.mk (f b) := by
  rw [Submodule.Quotient.eq] at eq ⊢
  obtain ⟨y,hy⟩ := eq
  exact ⟨f y,by rw [← map_sub,hy,map_smul]⟩

omit [NumberField k] in
theorem carry_mono (h : Mono π τ list u v H x n) :
    Mono π τ list u v H (fun S g => f (x S g)) n := by
  intro S hs A ha
  have eq := h S hs A ha
  refine Prod.ext (funext fun i => carry_digit f ?_) (funext fun i => carry_digit f ?_)
  · exact congrFun (congrArg Prod.fst eq) i
  exact congrFun (congrArg Prod.snd eq) i

theorem carry_cross {z : GK k → T} (act : ∀ g y, f (ρ g y) = η g (f y))
    (hx : Cross F u v σ ρ H z) : Cross F u v σ η H (fun g => f (z g)) := by
  intro g g'
  simp only [hx g g',base,LinearMap.smul_apply,map_add,map_smul,act]

theorem carry_good (act : ∀ g y, f (ρ g y) = η g (f y))
    (local_map : ∀ z ∈ L, (fun g => f (z g)) ∈ L')
    (h : Good F u v σ ρ L I τ x H) :
    Good F u v σ η L' I τ (fun S g => f (x S g)) H := by
  refine ⟨carry_cross f act h.1,local_map _ h.2.1,?_,?_⟩
  · intro g hg
    exact (congrArg f (h.2.2.1 g hg)).trans f.map_zero
  intro i j hne
  exact (congrArg f (h.2.2.2 i j hne)).trans f.map_zero

theorem carry_integral (act : ∀ g y, f (ρ g y) = η g (f y))
    (local_map : ∀ z ∈ L, (fun g => f (z g)) ∈ L')
    (reg : regular π V) (detect : Detects π η L' I list)
    (prec : #H ≤ n) (mono : Mono π τ list u v H x n)
    (good : ∀ S ⊆ H, Good F u v σ ρ L I τ x S) :
    diff (fun S g => π • f (x S g)) ∅ H ∈ multiples π (#H) (GK k → V) := by
  have hm := carry_mono f mono
  have hg := fun S hs => carry_good f act local_map (good S hs)
  have checks := QAInterp.tests F u v σ η L' I τ list H (fun S g => f (x S g)) reg detect prec hm
    (fun S hs => (hg S hs).2.2.2) (fun S hs => (hg S hs).1)
    (fun S hs => (hg S hs).2.1) (fun S hs => (hg S hs).2.2.1)
  exact MRChecks.Integrality.integral _ _ _ _ _ _ _ _ _ checks H ∅ (by simp) (by simp)

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.carry_integral
