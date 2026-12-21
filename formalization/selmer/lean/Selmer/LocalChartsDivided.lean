import Selmer.LocalChartsActive

/-!
# Active charts from divided cocycles

When the original local cocycles arise from division in a scalar twist,
their projection is the sum of a character times an invariant vector
and a principal cocycle. This description supplies the cochain equations,
continuity, cup primitives and the residual principal test directly.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousFibre.Chart
open Primitive Bar ResidualRows

variable {E k V W G : Type*} [CommRing E] [Field k] [StarRing E] [StarRing k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group G]
  {N : G → Filter G} {L : G →* Module.End E V} {L₀ : G →* Module.End k W}
  {f : Translation.Form E V} {f₀ : Translation.Form k W}
  {χ : G →* E} {χ₀ : G →* k} {p : V →+ W}
  {A B : Type*} [AddCommGroup A] [Module E A] [AddCommGroup B] [Module E B]
  {b : B →ₗ[E] (G → V)}

structure Adjusted (L : G →* Module.End E V) (N : G → Filter G)
    (b : B →ₗ[E] (G → V)) where
  character : Active.Character N E
  z : B → V
  w : B → V
  inv : ∀ y g, L g (z y) = z y
  formula : ∀ y g, b y g = character.adjusted L (z y) (w y) g

namespace Adjusted

/-- Before reduction the vectors are invariant modulo the square of
the uniformizer. Arbitrary corrections to their lifts are permitted. -/
def of_twist {O U : Type*} [CommRing O] [AddCommGroup U] [Module O U]
    {P : G →* Module.End O U} (J : Active.Twist P L N)
    (z w : B → U) (x : B → G → U)
    (hU : ∀ y g, ∃ v, J.U g (z y) = z y + (J.π^2) • v)
    (dz : ∀ y, d0 P (z y + J.π • w y) = J.π • x y)
    (lift : ∀ y g, J.red (x y g) = b y g) : Adjusted L N b where
  character := J.character
  z y := J.red (z y)
  w y := J.red (w y)
  inv y := J.invariant (hU y)
  formula y g := (lift y g).symm.trans (J.project_divided (hU y) (dz y) g)

variable (D : Adjusted L N b)

include D in
theorem continuous (act : LC₁ N L) (y : B) : LC₁ N (b y) := by
  intro g
  apply ((D.character.cont g).and (act g)).mono
  intro h e
  rw [D.formula,D.formula]
  simp only [Active.Character.adjusted,Active.Character.pure,d0,e.1,e.2]

include D in
theorem closed (y : B) : d1 L (b y) = 0 := by
  rw [funext (D.formula y)]
  exact D.character.adjusted_closed L (D.inv y) (D.w y)

include D in
theorem exactness {t : E} (half : t+t=1)
    (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
    (triv : ∀ g, χ g = 1) (act : LC₁ N L) (y u : B) :
    ∃ z, LC₁ N z ∧ s1 χ z = cup11 f L (b y) (b u) := by
  rw [funext (D.formula y),funext (D.formula u)]
  exact D.character.exact f L χ sim triv act half D.inv D.w y u

variable (T : Transition p f χ f₀ χ₀ L L₀)

theorem reduced (y : B) (g : G) :
    p (b y g) = T.ρ (D.character.η g) • p (D.z y) + d0 L₀ (p (D.w y)) g := by
  rw [D.formula]
  simp only [Active.Character.adjusted,Active.Character.pure,d0,map_add,map_sub,T.smul,T.act]

theorem injective (invariant : ∃ g, L g = 1 ∧ IsUnit (D.character.η g))
    (hz : Function.Injective D.z) : Function.Injective b := by
  obtain ⟨g,hg,u⟩ := invariant
  intro y y' e
  have h := congrFun e g
  rw [D.formula,D.formula] at h
  simp only [Active.Character.adjusted,Active.Character.pure,d0,hg,Module.End.one_apply,
    sub_self,add_zero] at h
  obtain ⟨r,hr⟩ := u
  apply hz
  rw [← hr] at h
  have eq := congrArg (fun v => (↑r⁻¹ : E) • v) h
  simpa only [← mul_smul,Units.inv_mul,one_smul] using eq

/-- A complete chart without separate continuity, cocycle, primitive
or cochain-comparison inputs. The two residual vector tests concern
fixed vectors and the chosen adjustments of the original generators. -/
def chart (I : Ideal E) (a : A →ₗ[E] V) (δ : A →ₗ[E] B)
    (chain : ∀ x, d0 L (a x) = b (δ x))
    [Module.Projective E A] [Module.Projective E B]
    (ha : Function.Injective a) (hb : Function.Injective b)
    {t : E} (half : t+t=1)
    (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
    (triv : ∀ g, χ g = 1) (act : LC₁ N L)
    (nonzero : ∃ g, L₀ g = 1 ∧ T.ρ (D.character.η g) ≠ 0)
    (fixed : ∀ x, (∀ g, L₀ g x = x) → ∃ z, p (a z) = x)
    (adjust : ∀ y, p (D.z y) = 0 → ∃ z, p (a z) = p (D.w y)) :
    Chart p I f χ f₀ χ₀ (Positive.short a b δ (D.continuous act) chain D.closed)
      (T.short (Positive.short a b δ (D.continuous act) chain D.closed) rfl) :=
  short T I a b δ (D.continuous act) chain D.closed ha hb
    (principal_of_character a b (fun g => T.ρ (D.character.η g))
      (fun y => p (D.z y)) (fun y => p (D.w y)) (D.reduced T) nonzero fixed adjust)
    (D.exactness half sim triv act)

end Adjusted
end Selmer.ContinuousFibre.Chart

#print axioms Selmer.ContinuousFibre.Chart.Adjusted.of_twist
#print axioms Selmer.ContinuousFibre.Chart.Adjusted.injective
#print axioms Selmer.ContinuousFibre.Chart.Adjusted.chart
