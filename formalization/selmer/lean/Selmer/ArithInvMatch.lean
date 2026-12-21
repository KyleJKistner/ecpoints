import Selmer.ArithInvBuild
import Selmer.MixedTraceResidualModel

/-!
# Integral invariants with prescribed reductions

Exactness of the field product formula and one normalized site suffice
to identify every residual local functional. The integral product formula
is obtained in the construction, not assumed.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Boundary ScalarRealization ScalarRealization.Compact Subcomplex

variable {Γ S k : Type*} [Field k] [Group Γ] [Fintype S]
  {n : ℕ} {θ : ZMod n →+* k} {t : ZMod n} {ω : Γ →* ZMod n} {χ : Γ →* k}
  {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
  {H : Conditions χ N} {K : ∀ v, Conditions (χ.comp (A.loc v)) (O v)}

/-- Equality of scalar functionals evaluated on cohomology classes.
The comparison is at every site, including sites with zero H². -/
def Matches (T : MixedTrace.Data A ω N O)
    (char : ∀ g, θ (ω g) = χ g) (I : ∀ v, (K v).H2 →ₗ[k] k) : Prop :=
  ∀ v (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v)),
    θ (T.inv v z) = I v ((K v).cls ⟨_,MixedTrace.reduce_cycle θ char v z⟩)

namespace Control
variable (C : Control (A := A) θ ω H K) (D : Step θ t)
  (I : ∀ v, (K v).H2 →ₗ[k] k)
  (recip : ∀ x : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (C.cont v) x) = 0)
  (ex : Exact H K C.cont I)

omit [Fintype S] in
private theorem at_place [DecidableEq S] (v : S)
    (b : ScalarRealization.cycles (χ.comp (A.loc v)) (O v)) :
    ((0,fun w => ((Pi.single v b : ∀ w, ScalarRealization.cycles
      (χ.comp (A.loc w)) (O w)) w).val) : A.Top k) = A.atPlace v b.val := by
  refine Prod.ext rfl ?_
  funext w
  by_cases e : w = v
  · subst w; simp [Sites.atPlace]
  · simp [Sites.atPlace,e]

include D recip ex in
theorem construct_matching [Finite k] (hn : 0 < n) (v : S)
    (van : Vanishing (χ.comp (A.loc v)) (O v)) (onto : Function.Surjective (I v)) :
    ∃ (T : MixedTrace.Data A ω N O) (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v)),
      T.inv v z = 1 ∧ Matches (K := K) T C.char I := by
  classical
  obtain ⟨T,z,b,hz,hb,unit⟩ := C.construct D I recip (MixedTrace.zmod hn) v van onto
  let σ := Data.ofLocal A H K C.cont I recip
  have eq : Exact H K C.cont (ExcisionTrace.Arrow.invariant σ K) := by
    unfold σ
    rw [MixedTrace.invariant_ofLocal]
    exact ex
  have kill : Descends A χ (T.trace hn θ) N O := by
    have e : θ.toMonoidHom.comp ω = χ := MonoidHom.ext C.char
    rw [← e]
    exact T.descends hn θ
  have et : T.trace hn θ (A.atPlace v b.val) = 1 := by
    rw [← show (fun g h => θ (z.val g h)) = b.val from funext fun g => funext (hb g),
      T.value,hz,map_one]
  have es : σ.base (A.atPlace v b.val) = 1 := by
    rw [σ.base_value]
    exact (Data.ofLocal_inv A H K C.cont I recip v b).trans unit
  refine ⟨T,z,hz,?_⟩
  intro w y
  let u : ScalarRealization.cycles (χ.comp (A.loc w)) (O w) :=
    ⟨_,MixedTrace.reduce_cycle θ C.char w y⟩
  have h := MixedTrace.on_local_of_exact σ H K C.cont eq kill (Pi.single v b)
    (by rw [at_place]; exact es) (by rw [at_place]; exact et) (Pi.single w u)
  rw [at_place,σ.base_value] at h
  exact (T.value hn θ w y).symm.trans
    (h.trans (Data.ofLocal_inv A H K C.cont I recip w u))

end Control
end Selmer.ArithInv

#print axioms Selmer.ArithInv.Control.construct_matching
