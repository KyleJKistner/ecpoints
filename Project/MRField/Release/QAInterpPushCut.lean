import MRField.Release.QAInterpWorkingList

/-! Keep the same integral table on restricting or enlarging a coefficient
lattice. The ambient table supplies the saturated trace inclusion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7200
namespace QAInterp.Cut
open MRField Orbit SAV MRChecks.Power MRChecks.Interpolation
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p t m l M n h : ℕ}
    [hp : Fact p.Prime] {F : Grid k p m t l M} {u v : Fin l → Fin M} {b : Bool}
    {V U W : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup U] [Module (Coeff.O p t) U] [AddCommGroup W] [Module (Coeff.O p t) W]
    {ρ : GK k →* Module.End (Coeff.O p t) U}
    {x : Finset (Fin l) → GK k → U} {c : U} {j : Fin l} {J : Finset (Fin l)}
    (T : Cut F u v b ρ x c j J)
    (f : U →ₗ[Coeff.O p t] V) (σ : GK k →* Module.End (Coeff.O p t) V)
    (reg : regular (Coeff.pi p t) V) (equiv : ∀ g y, f (ρ g y) = σ g (f y))
local notation "π" => Coeff.pi p t
local notation "D" => insert j J
local notation "α" => actSign p t b

def push : Cut F u v b σ (fun H g => f (x H g)) (f c) j J where
  out := T.out
  reg := reg
  raw g H := f (T.raw g H)
  missing g := by rw [T.missing,map_zero]
  read g H hH := by
    have e := congrArg f (T.read g H hH)
    simpa only [eval,shifted,base,LinearMap.smul_apply,map_sum,map_smul,map_add,map_sub,equiv] using e
  cross H hH g a := by
    simpa only [base,LinearMap.smul_apply,map_smul,map_add,equiv] using
      congrArg f (T.cross H hH g a)

theorem push_realizes {sub : W →ₗ[Coeff.O p t] U} {σ' : GK k →* Module.End (Coeff.O p t) W}
    {B : QACorner.Facets (Coeff.pi p t) j J (GK k) W}
    (r : T.Realizes sub σ' h B) : (T.push f σ reg equiv).Realizes (f.comp sub) σ' h B where
  slope_eq := r.slope_eq
  base_eq := r.base_eq
  coeff g H hH := (congrArg f (r.coeff g H hH)).trans (map_smul _ _ _)
  other := r.other

theorem push_marked {i : Fin l} {a : Fin M} {τ : GK k} {z : U}
    (mark : T.Marked i a τ (Submodule.Quotient.mk z : Dig π n U)) :
    (T.push f σ reg equiv).Marked i a τ (Submodule.Quotient.mk (f z) : Dig π n V) := by
  refine ⟨(equiv _ _).symm.trans (congrArg f mark.fixed),?_,?_⟩
  · intro S hs hv
    obtain ⟨eq,read⟩ := mark.active S hs hv
    refine ⟨eq,(Submodule.Quotient.eq _).mpr ?_⟩
    obtain ⟨y,hy⟩ := (Submodule.Quotient.eq _).mp read
    exact ⟨f y,by rw [← map_sub,hy,map_smul]⟩
  intro S hs hv
  obtain ⟨eq,off⟩ := mark.omitted S hs hv
  exact ⟨eq,(congrArg f off).trans (map_zero _)⟩

end QAInterp.Cut
#print axioms QAInterp.Cut.push
#print axioms QAInterp.Cut.push_realizes
#print axioms QAInterp.Cut.push_marked
