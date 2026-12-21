import Selmer.ArithInvUnique
import Selmer.ExcisionTraceChain

/-!
# Change of precision and change of support for normalized traces

For the comparison at the higher level only generation there is used.
Conversely, generation at the lower level gives comparison on every
lower cycle, including cycles with no specified lift.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Primitive Boundary Filter ContinuousFibre RawFibre TraceExtension ScalarRealization
  ScalarRealization.Compact Subcomplex

variable {Γ S R E : Type*} [CommRing R] [CommRing E] [Group Γ]
  {ω : Γ →* R} {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}

theorem change_boundary (ψ : R →+* E) {x : A.Top R} (hx : x ∈ B A ω N O) :
    change A ψ x ∈ B A (ψ.toMonoidHom.comp ω) N O := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  refine ⟨fun g i => ψ (a g i),fun v g => ψ (b v g),lc₂_map ψ ha,
    fun v g => (hb v g).mono fun _ e => congrArg ψ e,Prod.ext ?_ ?_⟩
  · funext g h i
    simp [change,cob,Bar.s2,d₂]
  · funext v g h
    simp [change,cob,Bar.s1,Sites.restrict₂]

theorem change_place [DecidableEq S] (ψ : R →+* E) (v : S) (a : A.D v → A.D v → R) :
    change A ψ (A.atPlace v a) = A.atPlace v (fun g i => ψ (a g i)) := by
  refine Prod.ext ?_ ?_
  · funext g i j; exact map_zero ψ
  · funext w g i
    by_cases hw : w = v
    · subst w; simp [change,Sites.atPlace]
    · simp [change,Sites.atPlace,hw]

namespace Spans
variable {z : A.Top R} (gen : Spans A ω N O z)
    {f : A.Top R →ₗ[R] R} (hf : Descends A ω f N O)

include gen hf in
theorem compare (ψ : R →+* E) {g : A.Top E →ₗ[E] E}
    (hg : Descends A (ψ.toMonoidHom.comp ω) g N O)
    (same : g (change A ψ z) = ψ (f z))
    {x : A.Top R} (hx : x ∈ Z A ω N O) : g (change A ψ x) = ψ (f x) := by
  obtain ⟨a,ha⟩ := gen.2 _ hx
  have e : change A ψ (x - a • z) = change A ψ x - ψ a • change A ψ z := by
    refine Prod.ext ?_ ?_
    · funext i j l; simp [change]
    · funext v i j; simp [change]
  have eg := zero_on_B hg (change_boundary ψ ha)
  have ef := zero_on_B hf ha
  rw [e,map_sub,map_smul,same,smul_eq_mul,sub_eq_zero] at eg
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at ef
  rw [eg,ef,map_mul]

variable {G U : Type*} [Group G] {P : Sites G U}
    {M : G → Filter G} {Q : ∀ v, P.D v → Filter (P.D v)}
    (s : ExcisionTrace.Arrow A P) (hs : s.Continuous N O M Q)

include gen hf hs in
theorem compare_support (ψ : R →+* E) {g : P.Top E →ₗ[E] E}
    (hg : Descends P ((ψ.toMonoidHom.comp ω).comp s.φ) g M Q)
    (same : g (s.top E (change A ψ z)) = ψ (f z))
    {x : A.Top R} (hx : x ∈ Z A ω N O) :
    g (s.top E (change A ψ x)) = ψ (f x) :=
  gen.compare hf ψ (s.descends hs hg) same hx

section Precision
variable [Fintype S] [DecidableEq S] {v : S}
    {b : MixedTrace.cycles (ω.comp (A.loc v)) (O v)}
    (h : Spans A ω N O (A.atPlace v b.val))
    (iR : MixedTrace.SelfInjective R) (iE : MixedTrace.SelfInjective E)
    (T : MixedTrace.Data A ω N O) (ψ : R →+* E)
    (U : MixedTrace.Data A (ψ.toMonoidHom.comp ω) N O)
    (b' : MixedTrace.cycles ((ψ.toMonoidHom.comp ω).comp (A.loc v)) (O v))
    (lift : (fun g i => ψ (b.val g i)) = b'.val)
    (one : T.inv v b = 1) (one' : U.inv v b' = 1)

include h iR iE lift one one' in
theorem precision {x : A.Top R} (hx : x ∈ Z A ω N O) :
    U.base iE (change A ψ x) = ψ (T.base iR x) := by
  apply h.compare (T.base_descends iR) ψ (U.base_descends iE) _ hx
  rw [change_place,lift,T.base_value,U.base_value,one,one',map_one]

include h iR iE lift one one' in
theorem precision_inv (w : S) (a : MixedTrace.cycles (ω.comp (A.loc w)) (O w))
    (a' : MixedTrace.cycles ((ψ.toMonoidHom.comp ω).comp (A.loc w)) (O w))
    (red : (fun g i => ψ (a.val g i)) = a'.val) : U.inv w a' = ψ (T.inv w a) := by
  have e := h.precision iR iE T ψ U b' lift one one' (local_closed w a)
  rwa [change_place,red,U.base_value,T.base_value] at e

end Precision

include gen hf in
theorem homotopy (inj : MixedTrace.SelfInjective R)
    {g : A.Top R →ₗ[R] R} (hg : Descends A ω g N O) (same : f z = g z) :
    ∃ H : (Index4 A → R) →ₗ[R] R,
      ∀ x ∈ C A R N O, f x - g x = H (outgoing A ω x) := by
  obtain ⟨H,e⟩ := inj.factor ((outgoing A ω).comp (C A R N O).subtype)
    ((f-g).comp (C A R N O).subtype) (by
      intro x hx
      exact sub_eq_zero.mpr (gen.unique hf hg same
        ((closed_iff _ _).mpr ⟨x.property,hx⟩)))
  exact ⟨H,fun x hx => (e ⟨x,hx⟩).symm⟩

end Spans
end Selmer.ArithInv
#print axioms Selmer.ArithInv.Spans.compare_support
#print axioms Selmer.ArithInv.Spans.precision
#print axioms Selmer.ArithInv.Spans.precision_inv
#print axioms Selmer.ArithInv.Spans.homotopy
