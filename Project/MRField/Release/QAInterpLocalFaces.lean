import MRField.Release.QAInterpLocalInput

/-! Inputs to the fixed-prime and two-option tests, directly on the transported facets. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
namespace QAInterp
open MRField MRField.Orbit SAV Finset MRChecks.Power MRChecks.Interpolation MRChecks.Faces
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t m l M h₀ : ℕ}
    [hp : Fact p.Prime]
    {P V G : Type} [AddCommGroup P] [Module (Coeff.O p t) P]
    [AddCommGroup V] [Module (Coeff.O p t) V]
local notation "π" => Coeff.pi p t

theorem vanish_sat {R U : Type} [CommRing R] [AddCommGroup U] [Module R U]
    {r : R} (reg : regular r U) (I : Set G) : Sat r (vanish R U I) := by
  intro n x hx g hg
  apply reg n
  dsimp only
  rw [smul_zero]
  exact hx g hg

namespace Cut
variable {F : Grid k p m t l M} {u v : Fin l → Fin M} {b : Bool}
    {ρ : GK k →* Module.End (Coeff.O p t) V}
    {x : Finset (Fin l) → GK k → V} {c : V} {j : Fin l} {J : Finset (Fin l)}
    {T : Cut F u v b ρ x c j J}
    {inc : V →ₗ[Coeff.O p t] Trace A p t} (onT : T.OnTrace inc)
    {sub : P →ₗ[Coeff.O p t] V} {ρ' : GK k →* Module.End (Coeff.O p t) P}
    {Z : QACorner.Facets (Coeff.pi p t) j J (GK k) P}
    (R : T.Realizes sub ρ' h₀ Z) (τ : G → GK k) (ψ : GK k →* Indices p t)
local notation "X" => shifted F u v (actSign p t b) ρ x c
local notation "D" => insert j J
local notation "φ" => atVertex F u v b
include R

theorem Realizes.placed (S : Finset (Fin l)) (hs : S ⊂ D) (g : G) :
    π^h₀ • sub (eval π (Z.atSite τ) S g) = X S (τ g) := by
  rw [Z.eval_at]
  exact (R.proper (τ g) S hs).symm

theorem Realizes.vanish (inj : Function.Injective sub) (S : Finset (Fin l)) (hs : S ⊂ D)
    (I : Set G) (hz : ∀ g ∈ I, X S (τ g) = 0) :
    eval π (Z.atSite τ) S ∈ QAInterp.vanish (Coeff.O p t) P I :=
  fun g hg => Scaled.cancel sub T.reg inj (h := h₀) _
    ((R.placed τ S hs g).trans (hz g hg))

include onT

theorem Realizes.local_mem (S : Finset (Fin l)) (hs : S ⊂ D)
    (agree : ∀ g, φ S (τ g) = ψ (τ g)) :
    eval π (Z.atSite τ) S ∈ localPoint (inc.comp sub) τ ψ := by
  apply localPoint_sat (inc.comp sub) τ ψ h₀
  intro n
  have hv := onT.vertex (fun _ : Unit => Set.univ) (fun _ => φ S) S hs (fun _ _ _ => rfl)
  obtain ⟨y,hy⟩ := (hv n).2 ()
  refine ⟨y,fun g => ?_⟩
  rw [Pi.smul_apply,LinearMap.comp_apply,map_smul,R.placed τ S hs g,← agree]
  exact hy _ (Set.mem_univ _)

theorem Realizes.fixed (agree : ∀ S ⊂ D, ∀ g, φ S (τ g) = ψ (τ g)) :
    Z.fixed τ (localPoint (inc.comp sub) τ ψ) :=
  ⟨localPoint_sat _ _ _,fun S hs => R.local_mem onT τ ψ S hs (agree S hs)⟩

end Cut
end QAInterp
#print axioms QAInterp.vanish_sat
#print axioms QAInterp.Cut.Realizes.placed
#print axioms QAInterp.Cut.Realizes.vanish
#print axioms QAInterp.Cut.Realizes.local_mem
#print axioms QAInterp.Cut.Realizes.fixed
