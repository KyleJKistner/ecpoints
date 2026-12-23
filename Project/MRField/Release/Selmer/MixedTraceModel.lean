import MRField.Release.Selmer.MixedTrace
import MRField.Release.Selmer.MixedCup

/-!
# Paired model data from one integral normalization

Construct the integral trace internally. The residual duality hypotheses all
use the same scalar trace over the field, independent of the coefficient
ring. For two models with this normalization even the unrestricted reduced
traces agree. This proves cup agreement without a scalar H³ vanishing input.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedTrace.Data
open ContinuousFibre ResidualRows Boundary Subcomplex

variable {B k V W Γ S : Type*} [CommRing B] [StarRing B] [Finite B]
  [Field k] [StarRing k] [Finite k] [AddCommGroup V] [Module B V]
  [AddCommGroup W] [Module k W] [Group Γ] [Fintype S]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End B V} {L₀ : Γ →* Module.End k W}
  {F : Diagram A L N O} {G : Diagram A L₀ N O}
  {f : Translation.Form B V} {f₀ : Translation.Form k W}
  {χ : Γ →* B} {χ₀ : Γ →* k} {p : V →+ W}
  {n : ℕ} {ω : Γ →* ZMod n}

/-- Integral representation data and ordinary residual duality for the trace
constructed directly over the residue field. -/
structure Input (T : Data A ω N O) (hn : 0 < n) (φ : ZMod n →+* B)
    (red : Chart.Transition p f χ f₀ χ₀ L L₀)
    (charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ χ₀ F G) : Prop where
  character : ∀ g, φ (ω g) = χ g
  nil : ∃ m : ℕ, RingHom.ker red.ρ ^ m = ⊥
  odd : (2 : k) ≠ 0
  kernel : ∀ x, p x = 0 → x ∈ RingHom.ker red.ρ • (⊤ : Submodule B V)
  fix : ∀ r, red.ρ (star r) = red.ρ r
  sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y
  fixed : ∀ w, (∀ g, L₀ g w = w) → w = 0
  finite : ∀ v, FiniteDimensional k (HAt A L₀ O v)
  dims : ∀ v, Module.finrank k (HAt A L₀ O v) ≤ 2 * Module.finrank k (positiveAt G v)
  tateDual : ∀ a, Cycle A L₀ O a → (∀ z, Cycle A L₀ O z →
    tate A L₀ f₀ (T.trace hn (red.ρ.comp φ)) a z = 0) → ∃ w, a = bd A L₀ w
  compact : CompactDuality A L₀ N O f₀ (T.trace hn (red.ρ.comp φ))
  globalDual : GlobalDuality A L₀ N O f₀ (T.trace hn (red.ρ.comp φ))
  topDual : ContinuousTail.TopDuality G
  cd : charts.residualTail.FieldCD

namespace Input
variable {red : Chart.Transition p f χ f₀ χ₀ L L₀}
  {charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ χ₀ F G}
  {T : Data A ω N O} {hn : 0 < n} {φ : ZMod n →+* B}
  (D : T.Input hn φ red charts)

/-- Supply the integral trace and its boundary identity to the model. -/
def model : MixedModel.Data red charts where
  nil := D.nil
  odd := D.odd
  kernel := D.kernel
  fix := D.fix
  sim := D.sim
  tr := T.trace hn φ
  kill := by
    have e : φ.toMonoidHom.comp ω = χ := MonoidHom.ext D.character
    rw [← e]
    exact T.descends hn φ
  fixed := D.fixed
  finite := D.finite
  dims := D.dims
  tateDual := by rw [T.reduced_eq]; exact D.tateDual
  compact := by rw [T.reduced_eq]; exact D.compact
  globalDual := by rw [T.reduced_eq]; exact D.globalDual
  topDual := D.topDual
  cd := D.cd

variable {C U : Type*} [CommRing C] [StarRing C] [Finite C]
  [AddCommGroup U] [Module C U] {L' : Γ →* Module.End C U}
  {H : Diagram A L' N O} {f' : Translation.Form C U} {χ' : Γ →* C} {q : U →+ W}
  {red' : Chart.Transition q f' χ' f₀ χ₀ L' L₀}
  {charts' : Chart.Family q (RingHom.ker red'.ρ) f' χ' f₀ χ₀ H G}
  {ψ : ZMod n →+* C} (D' : T.Input hn ψ red' charts')

theorem same_trace : reducedTrace A red'.surj D'.model.tr =
    reducedTrace A red.surj D.model.tr :=
  T.reduced_congr hn ψ red'.surj φ red.surj

theorem agree : D.model.Agree D'.model := by
  intro w
  rw [D.same_trace D']

/-- With one shared integral normalization the residual comparison holds on
all cochains. Neither closedness nor comparison of specially chosen lifts
is necessary for this identity. -/
theorem cup_agreement {π : B →+* C} {r : V →+ U} (P : FibreMorphism.Data F H π r)
    (sq : ∀ v, q (r v) = p v) (x : F.X) (y : F.Y) :
    red'.ρ (D'.model.cups.P (P.two y) (P.one x)) = red.ρ (D.model.cups.P y x) := by
  have e : one A q (P.one x).val = one A p x.val := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext g; exact sq _
    · funext v g; exact sq _
    · funext v; exact sq _
  have a : two A q (P.two y).val = two A p y.val := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext g i; exact sq _
    · funext v g i; exact sq _
    · funext v g; exact sq _
  rw [D'.model.reduce_left,D.model.reduce_left,e,a,D.same_trace D']

end Input
end Selmer.MixedTrace.Data

#print axioms Selmer.MixedTrace.Data.Input.model
#print axioms Selmer.MixedTrace.Data.Input.same_trace
#print axioms Selmer.MixedTrace.Data.Input.agree
#print axioms Selmer.MixedTrace.Data.Input.cup_agreement
