import MRField.Release.Selmer.ContinuousTailPT

/-!
# Arithmetic inputs for the continuous Selmer tail, over a field

The inputs are now cohomological dimension for the ordinary coefficient
modules, and surjectivity of the map on global and local H². There are
no cohomology vanishing assumptions on the Selmer fibre.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousTail
open Filter Primitive Boundary ContinuousFibre ResidualSplitting Extension

variable {E V k W G S : Type*} [CommRing E] [AddCommGroup V] [Module E V]
    [Field k] [AddCommGroup W] [Module k W]

theorem vanishes_of_subsingleton {P Q D : Type*} [AddCommGroup P] [Module k P]
    [AddCommGroup Q] [Module k Q] [AddCommGroup D] [Module k D]
    {f : P →ₗ[k] Q} {g : Q →ₗ[k] D} (h : Subsingleton (ordinary f g)) :
    Vanishes f g := by
  intro x hx
  have hz : (image f g).mkQ ⟨x,hx⟩ = 0 := h.elim _ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
  exact hz

variable [Group G] {A : Sites G S} {L : G →* Module.End E V} {L₀ : G →* Module.End k W}
    {N : G → Filter G} {O : ∀ v, A.D v → Filter (A.D v)}
    {F : Diagram A L N O} {F₀ : Diagram A L₀ N O}

namespace Extension
variable (T : Extension F) (T₀ : Extension F₀) {p : V →+ W} {m : Ideal E}
    (surj : Function.Surjective p)
    (ker : ∀ x, p x = 0 ↔ x ∈ multiples m V)
    (act : ∀ g x, p (L g x) = L₀ g (p x))
    (red : ∀ v x, x ∈ T.U v → p x ∈ T₀.U v)
    (onto : ∀ v y, y ∈ T₀.U v → ∃ x ∈ T.U v, p x = y)

/-- Global, local and ordinary-line field cohomology vanish above two. -/
structure FieldCD : Prop where
  gl : ∀ i : ℕ, Subsingleton (ordinary (globalD F₀ (i+2)) (globalD F₀ (i+3)))
  loc : ∀ v (i : ℕ), Subsingleton (ordinary (localD F₀ v (i+2)) (localD F₀ v (i+3)))
  pos : ∀ v (i : ℕ), Subsingleton (ordinary (T₀.positiveD v (i+2)) (T₀.positiveD v (i+3)))

variable [Finite E] [m.IsMaximal] {n : ℕ} (nil : m ^ n = ⊥) [∀ v, Module.Projective E (T.U v)]

include surj ker act red onto nil in
theorem aboveTwo_of_field (cd : T₀.FieldCD) : T.AboveTwo m := by
  have locAct (v : S) (g : A.D v) (x : V) :
      p ((L.comp (A.loc v)) g x) = (L₀.comp (A.loc v)) g (p x) := act _ x
  constructor
  · intro i
    exact exact_of_field surj ker act F.mul F.act F₀.act (i+2)
      (vanishes_of_subsingleton (cd.gl i))
  · intro v i
    exact exact_of_field surj ker (locAct v) (F.local_mul v) (F.action v) (F₀.action v)
      (i+2) (vanishes_of_subsingleton (cd.loc v i))
  · intro v i
    exact positive_exact_of_field ker (locAct v) (T.U v) (T₀.U v) (red v) (onto v)
      (T.stable v) (T₀.stable v) nil (F.local_mul v) (F.action v) (F₀.action v)
      (i+2) (vanishes_of_subsingleton (cd.pos v i))

include surj ker act red onto nil in
theorem exact_of_pt (degree2 : ∀ v, (F.pos v).u2 = values2 (T.U v) (O v))
    (cd : T₀.FieldCD) (pt : Function.Surjective (restrictionH2 F₀)) :
    Tail.ExactMod m T.g (T.d 0) ∧ ∀ i, Tail.ExactMod m (T.d i) (T.d (i+1)) := by
  have hcd := T.aboveTwo_of_field T₀ surj ker act red onto nil cd
  exact ⟨T.he m degree2 hcd (T.onto_of_pt F₀ surj ker act pt),T.hh m hcd⟩

end Extension
end Selmer.ContinuousTail

#print axioms Selmer.ContinuousTail.Extension.aboveTwo_of_field
#print axioms Selmer.ContinuousTail.Extension.exact_of_pt
