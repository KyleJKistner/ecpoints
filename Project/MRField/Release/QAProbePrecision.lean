import MRField.Release.QAProbeGrid

/-! Bounds from square-free residual coefficients. No finite instances
on the old polynomial modules, or their automorphisms, are required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace QAProbe.Archive
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open MRChecks.Layout Finset Filter Local
open scoped Classical
variable {l p : ℕ} [Fact p.Prime] {Λ : Type} {W : Plan p l Λ}
  {G : Type} [Group G] (T : Archive W G)

/-- The three uniqueness clauses of the polynomial modules, in the form
used by Expansion.Box.unique and Primitive.Data.unique. -/
structure Coordinates where
  scalar : ∀ d, Finset (Fin l) → (T.sheet d).A → ZMod p
  left : ∀ d x y, (∀ H ⊆ W.J, (T.sheet d).X x H = (T.sheet d).X y H) → x = y
  right : ∀ d x y, (∀ H ⊆ W.J, (T.sheet d).Y x H = (T.sheet d).Y y H) → x = y
  center : ∀ d x y, (∀ H ⊆ W.J, scalar d H x = scalar d H y) → x = y

/-- Independent of the dimensions of any ambient integral modules. -/
def precision (W : Plan p l Λ) : ℕ :=
  p ^ ((Module.finrank (ZMod p) W.V + Module.finrank (ZMod p) W.W + 1) * 2 ^ W.J.card)

namespace Coordinates
variable {T} (R : T.Coordinates)

abbrev Digits (W : Plan p l Λ) := ↥W.J.powerset → W.V × W.W × ZMod p

def digits (d : Boxes W) (g : G) : Digits W :=
  fun H => ((T.sheet d).X ((T.sheet d).x g) H.val,
    (T.sheet d).Y ((T.sheet d).y g) H.val, R.scalar d H.val ((T.sheet d).b g))

theorem ext_state (d : Boxes W) {g h : G} (he : R.digits d g = R.digits d h) :
    T.state d g = T.state d h := by
  refine Prod.ext (R.left d _ _ ?_) (Prod.ext (R.right d _ _ ?_) (R.center d _ _ ?_))
  · exact fun H hh => congrArg Prod.fst (congrFun he ⟨H,mem_powerset.mpr hh⟩)
  · exact fun H hh => congrArg (fun v => v.2.1) (congrFun he ⟨H,mem_powerset.mpr hh⟩)
  · exact fun H hh => congrArg (fun v => v.2.2) (congrFun he ⟨H,mem_powerset.mpr hh⟩)

section Size
variable [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]

theorem digit_count : Nat.card (Digits W) = precision W := by
  rw [Digits,Nat.card_fun,Nat.card_prod,Nat.card_prod,Nat.card_zmod,
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := W.V),
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := W.W),
    Nat.card_zmod,Nat.card_eq_fintype_card,Fintype.card_coe,card_powerset,
    precision,pow_mul,pow_succ,pow_add,mul_assoc]

include R in
theorem bounded : T.Bounded (precision W) := by
  have : Finite W.V := Module.finite_of_finite (ZMod p)
  have : Finite W.W := Module.finite_of_finite (ZMod p)
  intro d
  let f : Set.range (T.state d) → Digits W := fun a => R.digits d a.prop.choose
  have hf : Function.Injective f := by
    intro a b e
    exact Subtype.ext (a.prop.choose_spec.symm.trans ((R.ext_state d e).trans b.prop.choose_spec))
  exact ⟨Set.finite_coe_iff.mp (Finite.of_injective f hf),
    (Nat.card_le_card_of_injective f hf).trans_eq digit_count⟩

end Size

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {U : Archive W (GK K)} (D : U.Coordinates)

omit [NumberField K] in
theorem continuous (lc : ∀ d H, IsLocallyConstant (fun g => D.digits d g H)) :
    U.ContinuousSheets := by
  intro d
  have hs : IsLocallyConstant (U.state d) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [eventually_all.mpr (fun H =>
      (IsLocallyConstant.iff_eventually_eq _).mp (lc d H) g)] with h hh
    exact D.ext_state d (funext hh)
  exact ⟨hs.comp Prod.fst,hs.comp (fun v => v.2.1),hs.comp (fun v => v.2.2)⟩

theorem unramified {S : FinPlace K → Prop}
    (hu : ∀ (q : Nat.Primes) (ρ : qbar →+* Qpbar q), ¬ S (finPlace K ρ) →
      ∀ g ∈ inertiaAt K ρ, ∀ d H, D.digits d g H = D.digits d 1 H) :
    U.Unramified S := by
  intro q ρ hout g hg d
  have he := (D.ext_state d (funext (hu q ρ hout g hg d))).trans (U.state_one d)
  simpa only [state,Prod.mk.injEq] using he

end Coordinates
end QAProbe.Archive
#print axioms QAProbe.Archive.Coordinates.bounded
#print axioms QAProbe.Archive.Coordinates.continuous
#print axioms QAProbe.Archive.Coordinates.unramified
