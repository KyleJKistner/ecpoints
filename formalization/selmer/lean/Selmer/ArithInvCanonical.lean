import Selmer.ArithInvFinite

/-!
# Normalization by compatible classes at the retained place

The comparison uses equality on local H². The specified representatives
at the two precisions or supports can differ by any continuous boundary.
At each lower precision the hypothesis Spans comes from Control.spans_at.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Boundary Primitive Filter TraceExtension ScalarRealization.Compact MixedTrace

variable {Γ S R E : Type*} [Group Γ] [CommRing R] [CommRing E]
    {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
    {ξ : Γ →* R}

def project (ψ : R →+* E) (a : cycles ξ N) :
    cycles (ψ.toMonoidHom.comp ξ) N :=
  ⟨fun g h => ψ (a.val g h),lc₂_map ψ a.property.1,by
    change d₂ _ _ = 0
    have e : d₂ ξ a.val = 0 := a.property.2
    funext g h i
    simpa only [d₂,map_sub,map_add,map_mul,map_zero,Pi.zero_apply] using
      congrArg ψ (congrFun (congrFun (congrFun e g) h) i)⟩

def reduceH2 (ψ : R →+* E) (ξ : Γ →* R) (N : Γ → Filter Γ) :
    H2 ξ N →+ H2 (ψ.toMonoidHom.comp ξ) N :=
  let f : cycles ξ N →+ cycles (ψ.toMonoidHom.comp ξ) N := {
    toFun := project ψ
    map_zero' := Subtype.ext (funext fun _ => funext fun _ => map_zero ψ)
    map_add' := fun a b => Subtype.ext (funext fun _ => funext fun _ => map_add ψ _ _) }
  QuotientAddGroup.lift (boundaries ξ N).toAddSubgroup
    ((cls _ _).toAddMonoidHom.comp f) (by
      intro z hz
      obtain ⟨b,hb,e⟩ := (cls_zero z).mp ((Submodule.Quotient.mk_eq_zero _).mpr hz)
      apply (cls_zero (project ψ z)).mpr
      refine ⟨ψ ∘ b,fun g => (hb g).mono fun _ h => congrArg ψ h,?_⟩
      change _ = fun g h => ψ (z.val g h)
      rw [← e]
      funext g h
      simp [Bar.s1])

theorem reduceH2_apply (ψ : R →+* E) (x : cycles ξ N) :
    reduceH2 ψ ξ N (cls ξ N x) = cls (ψ.toMonoidHom.comp ξ) N (project ψ x) := rfl

variable [Fintype S] [DecidableEq S] {n m : ℕ} [NeZero m] {ω : Γ →* ZMod n}
    (hn : 0 < n) (hm : 0 < m) (T : MixedTrace.Data A ω N O)
    (ψ : ZMod n →+* ZMod m) [Finite E] (φ : ZMod m →+* E)
    {v : S} (a : cycles (ω.comp (A.loc v)) (O v))
    {b : cycles ((ψ.toMonoidHom.comp ω).comp (A.loc v)) (O v)}
    (gen : Spans A (ψ.toMonoidHom.comp ω) N O (A.atPlace v b.val))
    (lift : reduceH2 ψ (ω.comp (A.loc v)) (O v) (cls (ω.comp (A.loc v)) (O v) a) =
      cls ((ψ.toMonoidHom.comp ω).comp (A.loc v)) (O v) b)
    (one : T.inv v a = 1)

include lift one in
theorem trace_at_class :
    T.trace hn ψ (A.atPlace v b.val) = 1 := by
  have e := congrArg (invariant (T.descends hn ψ) v) lift
  rw [reduceH2_apply] at e
  change T.trace hn ψ (A.atPlace v (fun g i => ψ (a.val g i))) =
    T.trace hn ψ (A.atPlace v b.val) at e
  rw [← e,T.value,one,map_one]

include gen lift one in
theorem Spans.canonical
    (U : MixedTrace.Data A (ψ.toMonoidHom.comp ω) N O) (one' : U.inv v b = 1) :
    Homotopic A (φ.toMonoidHom.comp (ψ.toMonoidHom.comp ω)) N O
      (T.trace hn (φ.comp ψ)) (U.trace hm φ) := by
  apply gen.lower hn hm T ψ φ U
  rw [trace_at_class hn T ψ a lift one,U.base_value,one']

section Support
variable {G J : Type*} [Group G] [Fintype J] [DecidableEq J] {P : Sites G J}
    {M : G → Filter G} {Q : ∀ v, P.D v → Filter (P.D v)}
    (s : ExcisionTrace.Arrow A P) (hs : s.Continuous N O M Q)

omit [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] in
def atTarget (w : J) (y : cycles (ξ.comp (A.loc (s.j w))) (O (s.j w))) :
    cycles ((ξ.comp s.φ).comp (P.loc w)) (Q w) :=
  ⟨fun g h => y.val (s.r w g) (s.r w h),by
    have e : (ξ.comp s.φ).comp (P.loc w) = (ξ.comp (A.loc (s.j w))).comp (s.r w) :=
      MonoidHom.ext fun g => congrArg ξ (s.square w g)
    rw [e]
    exact restrict_mem (s.r w) (hs.loc w) y⟩

omit [Fintype S] [Fintype J] in
theorem retained (w : J) (unique : ∀ j, s.j j = s.j w → j = w)
    (y : cycles (ξ.comp (A.loc (s.j w))) (O (s.j w))) :
    s.top R (A.atPlace (s.j w) y.val) = P.atPlace w (atTarget s hs w y).val := by
  refine Prod.ext rfl ?_
  funext j g h
  by_cases hj : j = w
  · subst j; simp [ExcisionTrace.Arrow.top,Sites.atPlace,atTarget]
  · have ne : s.j j ≠ s.j w := fun e => hj (unique j e)
    simp [ExcisionTrace.Arrow.top,Sites.atPlace,hj,ne]

include hs in
theorem Spans.canonical_support
    (w : J) (unique : ∀ j, s.j j = s.j w → j = w)
    (x : cycles (ω.comp (A.loc (s.j w))) (O (s.j w)))
    {y : cycles ((ψ.toMonoidHom.comp ω).comp (A.loc (s.j w))) (O (s.j w))}
    (span : Spans A (ψ.toMonoidHom.comp ω) N O (A.atPlace (s.j w) y.val))
    (red : reduceH2 ψ (ω.comp (A.loc (s.j w))) (O (s.j w)) (cls (ω.comp (A.loc (s.j w))) (O (s.j w)) x) =
      cls ((ψ.toMonoidHom.comp ω).comp (A.loc (s.j w))) (O (s.j w)) y) (unit : T.inv (s.j w) x = 1)
    (U : MixedTrace.Data P ((ψ.toMonoidHom.comp ω).comp s.φ) M Q)
    (y' : cycles (((ψ.toMonoidHom.comp ω).comp s.φ).comp (P.loc w)) (Q w))
    (compat : cls (((ψ.toMonoidHom.comp ω).comp s.φ).comp (P.loc w)) (Q w) (atTarget s hs w y) =
      cls (((ψ.toMonoidHom.comp ω).comp s.φ).comp (P.loc w)) (Q w) y') (unit' : U.inv w y' = 1) :
    Homotopic A (φ.toMonoidHom.comp (ψ.toMonoidHom.comp ω)) N O
      (T.trace hn (φ.comp ψ)) ((U.trace hm φ).comp (s.top E)) := by
  apply span.lower_support hn hm T ψ φ s hs U
  rw [trace_at_class hn T ψ x red unit,retained s hs w unique,U.base_value]
  exact ((congrArg (classInv U w) compat).trans unit').symm

end Support
end Selmer.ArithInv
#print axioms Selmer.ArithInv.reduceH2
#print axioms Selmer.ArithInv.trace_at_class
#print axioms Selmer.ArithInv.Spans.canonical
#print axioms Selmer.ArithInv.Spans.canonical_support
