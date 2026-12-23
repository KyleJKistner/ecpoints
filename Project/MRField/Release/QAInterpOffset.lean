import MRField.Release.QAInterpNativeBounds
import MRField.Release.QAInterpWorkingTable

/-! Multiplying the chosen representative by any power before passing
to a second lattice preserves the actual proper point equations. The
relative loss compares that scaled input only with the final image. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8400
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit SAV MRChecks.Power Finset
open scoped Classical

section
variable {R V W U : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]
    {π : R} {e a h n : ℕ}
    (f : V →ₗ[R] W) (inc : U →ₗ[R] W) (proj : W →ₗ[R] U)
    (inside : ∀ y, π^a • f y ∈ LinearMap.range inc)
    (ret : ∀ y, proj (inc y) = π^e • y)

include inside ret in
theorem relative_precision (budget : h+a ≤ n)
    {x : V} (hx : x ∈ multiples π n V) : proj (f x) ∈ multiples π (e+h) U := by
  obtain ⟨y,hy⟩ := weaken π budget hx
  obtain ⟨u,hu⟩ := inside y
  refine ⟨u,?_⟩
  rw [hy,map_smul,pow_add π h,mul_smul,← hu,map_smul,ret,smul_comm,pow_add π,mul_smul]

end

namespace Working
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t m l M : ℕ}
    [hp : Fact p.Prime] {P : QADuality.Piece A p t} (L : Working P)
    {F : Grid k p m t l M} {u v : Fin l → Fin M} {b : Bool}
    {j : Fin l} {J : Finset (Fin l)} {c : L.space}
    {x : Finset (Fin l) → GK k → L.space}
    (C : Cut F u v b L.rep x c j J)
    (o : ℕ)
local notation "π" => Coeff.pi p t

abbrev raised : ↥L.space →ₗ[Coeff.O p t] ↥P.lattice := π^o • L.space.subtype

omit [NumberField k] in
theorem raised_equiv (g : GK k) (y : L.space) :
    L.raised o (L.rep g y) = P.representation g (L.raised o y) :=
  (map_smul (P.representation g) (π^o) y.val).symm

abbrev raised_cut := C.push (L.raised o) P.representation P.regular (L.raised_equiv o)

theorem raised_onTrace (H : (C.push L.space.subtype P.representation P.regular (fun _ _ => rfl)).OnTrace
    P.lattice.subtype) : (L.raised_cut C o).OnTrace P.lattice.subtype := by
  refine ⟨H.inj,H.equivariant,H.reflects,fun S hs => ?_⟩
  have eq : (fun g => P.lattice.subtype (L.raised o (x S g))) =
      π^o • (fun g => P.lattice.subtype (L.space.subtype (x S g))) := by
    funext g
    exact map_smul P.lattice.subtype _ _
  exact eq.symm ▸ (Submodule.smul_mem _ (π^o) (H.global S hs))

end Working
end QAInterp
#print axioms QAInterp.relative_precision
#print axioms QAInterp.Working.raised_equiv
#print axioms QAInterp.Working.raised_onTrace
