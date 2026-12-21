import Selmer.RowsAlignment
import Selmer.ExcisionMapsProduct
import Selmer.ExcisionTraceOmission

/-!
# Excision directly between endpoint cochains

A pullback from the intermediate diagram admits an explicit right inverse
in degrees one and two in the silent case. Composing that right inverse
with the other pullback gives a map of endpoint complexes in precisely
the degrees used by the matrix comparison. We compare the two scalar
traces on the intermediate product before transporting any matrices.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace

open Filter Boundary RawFibre Subcomplex ContinuousFibre ScalarRealization.Compact

variable {Γ Γ₁ Γ₂ S S₁ S₂ E V : Type*} [Group Γ] [Group Γ₁] [Group Γ₂]
  [CommRing E] [AddCommGroup V] [Module E V]
  {A : Sites Γ S} {B : Sites Γ₁ S₁} {D : Sites Γ₂ S₂}
  {L : Γ →* Module.End E V} {L₁ : Γ₁ →* Module.End E V}
  {L₂ : Γ₂ →* Module.End E V}
  {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {N₁ : Γ₁ → Filter Γ₁} {O₁ : ∀ v, B.D v → Filter (B.D v)}
  {N₂ : Γ₂ → Filter Γ₂} {O₂ : ∀ v, D.D v → Filter (D.D v)}
  {F : Diagram A L N O} {K : Diagram B L₁ N₁ O₁} {H : Diagram D L₂ N₂ O₂}
  {q : Arrow A B} {r : Arrow A D}

/-- A section of the first arrow on the terms needed by the comparison.
The section need only commute with the middle differential and preserve
closed elements in degree two. -/
structure SpanSection (C : q.Fits F K) where
  one : K.X →ₗ[E] F.X
  two : K.Y →ₗ[E] F.Y
  comm : ∀ x, F.differential₁ (one x) = two (K.differential₁ x)
  cycles : ∀ z, upper B L₁ z.val = 0 → upper A L (two z).val = 0
  left : ∀ x, C.one (one x) = x
  right : ∀ z, C.two (two z) = z

namespace SpanSection

variable {C : q.Fits F K} (J : SpanSection C) (P : r.Fits F H)

def forward : K.X →ₗ[E] H.X := P.one.comp J.one
def second : K.Y →ₗ[E] H.Y := P.two.comp J.two

theorem middle (x : K.X) :
    H.differential₁ (J.forward P x) = J.second P (K.differential₁ x) := by
  rw [forward,second,LinearMap.comp_apply,P.comm,J.comm,LinearMap.comp_apply]

theorem closed {U W : Type*} [AddCommGroup U] [Module E U] [AddCommGroup W] [Module E W]
    {g : K.Y →ₗ[E] U} {g' : H.Y →ₗ[E] W}
    (src : ∀ z, g z = 0 ↔ upper B L₁ z.val = 0)
    (dst : ∀ z, g' z = 0 ↔ upper D L₂ z.val = 0)
    (z : K.Y) (hz : g z = 0) : g' (J.second P z) = 0 :=
  P.cycles_of_criterion F.criterion dst _ ((F.criterion _).mpr (J.cycles _ ((src z).mp hz)))


variable [StarRing E] {k : Type*} [Field k] [Algebra k E] [FiniteDimensional k E]
  [Fintype S₁] [Fintype S₂] {I : Ideal E}
  {f : Translation.Form E V} {χ : Γ →* k}
  (sim : ∀ g a b, f.pair (L g a) (L g b) = twist E χ g * f.pair a b)
  (good : ∀ v, (F.pos v).Good f ((twist E χ).comp (A.loc v)))
  (van : Vanishing χ N)
  (u : ScalarRealization.Data B (χ.comp q.φ) N₁ O₁)
  (v : ScalarRealization.Data D (χ.comp r.φ) N₂ O₂)
  (agree : q.EqualSum (O := O) r u v)

include sim good van agree in
/-- No trace on the intermediate diagram is used. Apply the scalar
comparison to the two lifted arguments, then cancel the first pullback. -/
theorem isometry (hs : ∀ a ∈ I, star a ∈ I)
    (x : K.X) (z : K.Y) (hx : K.differential₁ x ∈ I • (⊤ : Submodule E K.Y))
    (hz : upper B L₁ z.val = 0) :
    Ideal.Quotient.mk I (v.trace E (RawFibre.left D f L₂
      (J.second P z).val (J.forward P x).val)) =
    Ideal.Quotient.mk I (u.trace E (RawFibre.left B f L₁ z.val x.val)) := by
  have hx' : F.differential₁ (J.one x) ∈ I • (⊤ : Submodule E F.Y) := by
    rw [J.comm]
    exact Reduction.map_filtration J.two hx
  have eq := C.compare_product sim good van P u v hs agree (J.one x) (J.two z) hx'
    (J.cycles z hz)
  rw [J.left,J.right] at eq
  exact eq.symm

end SpanSection
end Selmer.ExcisionTrace

#print axioms Selmer.ExcisionTrace.SpanSection.isometry
