import MRField.Release.QACornerKummer

/-!
# Restriction and change of lift for twisted local tests

Changing the lift changes both the global point and the orbit coordinate.
The shift by the character of the conjugating element compensates for
the latter, even away from the first layer.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace QACorner.Kummer
open MRField MRField.Orbit SAV
variable {k K B C : Type} [Field k] [Field K] [Field B] [Field C]
    [Algebra k K] [Algebra k B] [Algebra k C] (A : AbVar k)
    {p t : ℕ} [Fact p.Prime] (φ : GK K →* Indices p t) (hc : IsLocallyConstant φ)
    (f : Lift k K B) (g : Lift k K B)
    {z : GK K → Change.fibre A p t K}

theorem comp (j : Lift k B C) (h : z ∈ Change.test A φ hc f) :
    z ∈ Change.test A φ hc (j.comp f) := by
  obtain ⟨y,hy⟩ := h
  refine ⟨Change.embed A p t j y,funext fun a => ?_⟩
  have ec : φ.comp (j.comp f).res = (φ.comp f.res).comp j.res :=
    MonoidHom.ext fun u => congrArg φ (Lift.res_comp j f u)
  have act : Change.model A (φ.comp (j.comp f).res) (Change.local_char _ _ hc) =
      Change.model A ((φ.comp f.res).comp j.res)
        (Change.local_char j _ (Change.local_char f φ hc)) := by
    congr 1
  rw [act,← Change.map_boundary A j _ (Change.local_char f φ hc),hy]
  change Change.embed A p t j (Change.embed A p t f (z (f.res (j.res a)))) =
    Change.embed A p t (j.comp f) (z ((j.comp f).res a))
  rw [Lift.res_comp]
  exact Subtype.ext (funext fun i => (A.map_comp j.top f.top _).symm)

theorem change_lift (base : f.base = g.base)
    (crossed : (Change.model A φ hc).crossed z) (h : z ∈ Change.test A φ hc f) :
    z ∈ Change.test A φ hc g := by
  obtain ⟨a,ha⟩ := f.exists_conjugate g base
  obtain ⟨y,hy⟩ := h
  let s := shift (LastStep p t) (A.Point (AlgebraicClosure B)) (φ a)
  let ρ := Change.model A (φ.comp f.res) (Change.local_char _ _ hc)
  have stable : ρ.stable s := shift_stable _ _ _ _ _
  have same : φ.comp g.res = φ.comp f.res := by
    refine MonoidHom.ext fun u => ?_
    have eq := congrArg φ (f.conjugate_res g ha u)
    rw [map_mul,map_mul,mul_comm _ (φ a)] at eq
    exact (mul_left_cancel eq).symm
  have act : Change.model A (φ.comp g.res) (Change.local_char _ _ hc) = ρ := by
    dsimp only [ρ]
    congr 1
  have agree (x : Change.fibre A p t K) :
      s (Change.embed A p t f ((Change.model A φ hc).act a x)) = Change.embed A p t g x := by
    have eq : f.top.comp (galHom k a) = g.top := AlgHom.ext ha
    apply Subtype.ext
    funext i
    change A.map f.top (A.act a (x.val ((φ a)⁻¹ * (φ a * i)))) = A.map g.top (x.val i)
    rw [inv_mul_cancel_left,AbVar.act,← A.map_comp,eq]
  refine ⟨s (y + Change.embed A p t f (z a)),funext fun u => ?_⟩
  rw [act,DiscreteAction.boundary_map _ stable]
  change s _ = Change.embed A p t g (z (g.res u))
  rw [← agree]
  apply congrArg s
  have eq := congrArg z (f.conjugate_res g ha u)
  rw [crossed.2,crossed.2] at eq
  have old : ρ.boundary y u = Change.embed A p t f (z (f.res u)) := congrFun hy u
  have term : (Change.model A φ hc).act a (z (g.res u)) =
      z (f.res u) + (Change.model A φ hc).act (f.res u) (z a) - z a := by
    rw [eq,add_sub_cancel_left]
  rw [term,map_sub,map_add,Change.map_action,← old]
  simp only [DiscreteAction.boundary,map_add,ρ]
  abel

end QACorner.Kummer
#print axioms QACorner.Kummer.comp
#print axioms QACorner.Kummer.change_lift
