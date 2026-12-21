import Selmer.ArithInvRead

/-!
# Canonical homotopy after any finite coefficient change

If two scalar trace representatives agree on one specified generator,
their extensions to a common finite coefficient ring agree up to a
linear homotopy. The homotopy acts on all raw degree-four tables. Its
identity holds on continuous compact cochains, even for a nonflat
change of precision.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Boundary Filter TraceExtension ScalarRealization.Compact Subcomplex MixedTrace

variable {Γ S E : Type*} [Group Γ] [CommRing E] [Finite E]
    {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
    {m : ℕ} {ξ : Γ →* ZMod m}

def Homotopic (A : Sites Γ S) (ω : Γ →* E) (N : Γ → Filter Γ)
    (O : ∀ v, A.D v → Filter (A.D v)) (F G : A.Top E →ₗ[E] E) : Prop :=
  ∃ H : (Index4 A → E) →ₗ[E] E,
    ∀ x ∈ C A E N O, F x - G x = H (outgoing A ω x)

omit [Finite E] in
theorem Homotopic.agree {ω : Γ →* E} {F G : A.Top E →ₗ[E] E}
    (h : Homotopic A ω N O F G) {x : A.Top E} (hx : x ∈ Z A ω N O) : F x = G x := by
  obtain ⟨H,e⟩ := h
  obtain ⟨c,d⟩ := (closed_iff _ _).mp hx
  exact sub_eq_zero.mp ((e _ c).trans (by rw [d,map_zero]))

theorem Spans.finite {z : A.Top (ZMod m)} (gen : Spans A ξ N O z)
    {f g : A.Top (ZMod m) →ₗ[ZMod m] ZMod m}
    (hf : Descends A ξ f N O) (hg : Descends A ξ g N O) (same : f z = g z)
    (hm : 0 < m) (φ : ZMod m →+* E)
    {F G : A.Top E →ₗ[E] E}
    (read : ∀ (u : E →+ ZMod m) (x : A.Top E),
      u (F x) - u (G x) = f (change A u x) - g (change A u x)) :
    Homotopic A (φ.toMonoidHom.comp ξ) N O F G := by
  letI := φ.toAlgebra
  obtain ⟨H,hH⟩ := gen.homotopy hf (zmod hm) hg same
  obtain ⟨D,hD⟩ := extend_functional (zmod_separates hm E) H
  refine ⟨D,fun x hx => ?_⟩
  apply zmod_separates hm E
  intro u
  rw [map_sub,hD]
  have e : outgoing A ξ (change A u x) = fun i => u (outgoing A (φ.toMonoidHom.comp ξ) x i) :=
    outgoing_add (ω := ξ) hm φ (.id _) u.toAddMonoidHom x
  rw [← e]
  exact (read u.toAddMonoidHom x).trans (hH _ (read_continuous u.toAddMonoidHom hx))

variable [Fintype S] {n : ℕ} {ω : Γ →* ZMod n} [NeZero m]
    (hn : 0 < n) (hm : 0 < m) (T : MixedTrace.Data A ω N O)
    (ψ : ZMod n →+* ZMod m)
    {z : A.Top (ZMod m)} (gen : Spans A (ψ.toMonoidHom.comp ω) N O z)
    (φ : ZMod m →+* E)

include gen in
theorem Spans.lower (U : MixedTrace.Data A (ψ.toMonoidHom.comp ω) N O)
    (same : T.trace hn ψ z = U.base (zmod hm) z) :
    Homotopic A (φ.toMonoidHom.comp (ψ.toMonoidHom.comp ω)) N O
      (T.trace hn (φ.comp ψ)) (U.trace hm φ) := by
  letI := φ.toAlgebra
  refine gen.finite (T.descends hn ψ) (U.base_descends (zmod hm)) same hm φ ?_
  intro u x
  let v : E →ₗ[ZMod m] ZMod m := {
    toAddHom := u.toAddHom
    map_smul' := fun r y => additive_mul hm φ (.id _) u r y }
  exact congrArg₂ (· - ·) (read_add T hn (φ.comp ψ) ψ u x)
    (U.read (zmod hm) E (zmod_separates hm E) v x)

variable {G J : Type*} [Group G] [Fintype J] {P : Sites G J}
    {M : G → Filter G} {Q : ∀ v, P.D v → Filter (P.D v)}
    (s : ExcisionTrace.Arrow A P) (hs : s.Continuous N O M Q)

include gen hs in
theorem Spans.lower_support
    (U : MixedTrace.Data P ((ψ.toMonoidHom.comp ω).comp s.φ) M Q)
    (same : T.trace hn ψ z = U.base (zmod hm) (s.top _ z)) :
    Homotopic A (φ.toMonoidHom.comp (ψ.toMonoidHom.comp ω)) N O
      (T.trace hn (φ.comp ψ)) ((U.trace hm φ).comp (s.top E)) := by
  letI := φ.toAlgebra
  refine gen.finite (T.descends hn ψ) (s.descends hs (U.base_descends (zmod hm))) same hm φ ?_
  intro u x
  let v : E →ₗ[ZMod m] ZMod m := {
    toAddHom := u.toAddHom
    map_smul' := fun r y => additive_mul hm φ (.id _) u r y }
  exact congrArg₂ (· - ·) (read_add T hn (φ.comp ψ) ψ u x)
    (U.read (zmod hm) E (zmod_separates hm E) v (s.top E x))

end Selmer.ArithInv
#print axioms Selmer.ArithInv.Homotopic.agree
#print axioms Selmer.ArithInv.Spans.finite
#print axioms Selmer.ArithInv.Spans.lower
#print axioms Selmer.ArithInv.Spans.lower_support
