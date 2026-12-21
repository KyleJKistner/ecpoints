import Selmer.RowsAlignment
import Selmer.ExcisionMapsProduct

/-!
# Excision from the ordinary global alignment and scalar trace comparison

Use the signed cup homotopy on each fibre to compare only the traced
left product. A trace homotopy on scalar cochains suffices. For traces
from normalized scalar data, compatibility of the sums of local
invariants supplies the homotopy.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace.Arrow.Fits

open Matrix Reduction Filter Boundary RawFibre Subcomplex ContinuousFibre

variable {Γ Λ S S' E V ι : Type*} [Group Γ] [Group Λ] [CommRing E] [StarRing E]
  [AddCommGroup V] [Module E V] [Fintype ι] [DecidableEq ι] [Finite E]
  {A : Sites Γ S} {B : Sites Λ S'} {e : Arrow A B}
  {L : Γ →* Module.End E V} {L' : Λ →* Module.End E V}
  {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {N' : Λ → Filter Λ} {O' : ∀ v, B.D v → Filter (B.D v)}
  {F : Diagram A L N O} {K : Diagram B L' N' O'} (C : e.Fits F K)
  {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] [Module E P] [Module E Q]
  {J : ℕ → Type*} [∀ i, AddCommGroup (J i)] [∀ i, Module E (J i)]
  {J' : ℕ → Type*} [∀ i, AddCommGroup (J' i)] [∀ i, Module E (J' i)]
  {g : F.Y →ₗ[E] J 0} {g' : K.Y →ₗ[E] J' 0}
  {d : ∀ i, J i →ₗ[E] J (i+1)} {d' : ∀ i, J' i →ₗ[E] J' (i+1)}
  {j : P →ₗ[E] J 0} {j' : Q →ₗ[E] J' 0}
  {M M' : Matrix ι ι E} {I : Ideal E} {t : E}
  {T : Tail.Model F.differential₀ F.differential₁ g d j (Reduction.action M)}
  {U : Tail.Model K.differential₀ K.differential₁ g' d' j' (Reduction.action M')}
  {h : (ι → E) →ₗ[E] F.X} {h' : (ι → E) →ₗ[E] K.X}
  {f : Translation.Form E V} {χ : Γ →* E} {χ' : Λ →* E}
  {tr : A.Top E →ₗ[E] E} {tr' : B.Top E →ₗ[E] E}
  (src : Admissible A L F.X F.Y F.B f χ N O)
  (dst : Admissible B L' K.X K.Y K.B f χ' N' O')
  (kill : Descends A χ tr N O) (kill' : Descends B χ' tr' N' O')
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  (sim' : ∀ g x y, f.pair (L' g x) (L' g y) = χ' g * f.pair x y)
  (criterion : ∀ y, g y = 0 ↔ upper A L y.val = 0)
  (criterion' : ∀ y, g' y = 0 ↔ upper B L' y.val = 0)
  (fix : ∀ r, Ideal.Quotient.mk I (star r) = Ideal.Quotient.mk I r)



open ScalarRealization.Compact ResidualRows

variable (model : Presentation.IsPresentation I t h (src.evaluated kill sim F.stable).cups T)
  (model' : Presentation.IsPresentation I t h' (dst.evaluated kill' sim' K.stable).cups U)
  (align : ∀ i, ∃ w, C.one (h (Pi.single i 1)) -
    (h' (Pi.single i 1) + K.differential₀ w) ∈ I • (⊤ : Submodule E K.X))
  (good : ∀ v, (F.pos v).Good f (χ.comp (A.loc v)))

include criterion criterion' fix model model' good

include align in
theorem joined_of_trace
    (hom : ∃ H : (Index4 A → E) →ₗ[E] E, ∀ z ∈ ScalarRealization.Compact.C A E N O,
      tr' (e.top E z) - tr z = H (outgoing A χ z)) :
    Transfer.Joined I M M' := by
  have hs : ∀ r ∈ I, star r ∈ I := by
    intro r hr
    rw [← Ideal.Quotient.eq_zero_iff_mem,fix,Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  exact C.joined src dst kill kill' sim sim' criterion criterion' fix model model' align
    (C.isometry sim good hs hom)

variable {k : Type*} [Field k] [Algebra k E] [FiniteDimensional k E]
  [Fintype S] [Fintype S'] {χ₀ : Γ →* k}
  (u : ScalarRealization.Data A χ₀ N O)
  (v : ScalarRealization.Data B (χ₀.comp e.φ) N' O')
  (source : ∀ z, tr z = u.trace E z)
  (target : ∀ z, tr' z = v.trace E z)
  (character : χ = ScalarRealization.Compact.twist E χ₀)
  (vanish : Vanishing χ₀ N) (agreement : e.Compatible u v)

include source target character vanish agreement

include align in
theorem joined_scalar : Transfer.Joined I M M' := by
  have hs : ∀ r ∈ I, star r ∈ I := by
    intro r hr
    rw [← Ideal.Quotient.eq_zero_iff_mem,fix,Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  refine C.joined src dst kill kill' sim sim' criterion criterion' fix model model' align ?_
  intro x z hx hz
  rw [source,target]
  rw [character] at sim good
  exact C.scalar_isometry sim good vanish hs u v agreement x z hx hz


variable {Z : Type*} [AddCommGroup Z] [Module k Z] {L₀ : Λ →* Module.End k Z}
  (G : Diagram B L₀ N' O') {p : V →+ Z} [I.IsMaximal] {n : ℕ}

include C in
set_option maxHeartbeats 800000 in
/-- In this version, the transport data concern only global residual
classes and ordinary scalar invariants. Local correction cochains,
the dual bases and all contracted coordinates are handled internally. -/
theorem joined_global
    (nil : I ^ n = ⊥) (projective : ∀ a, (K.pos a).Terms)
    (ker : ∀ x, p x = 0 ↔ x ∈ I • (⊤ : Submodule E V))
    (act : ∀ g x, p (L' g x) = L₀ g (p x))
    (low : ∀ a, LowTerms p (K.pos a) (G.pos a)) (surj : Function.Surjective p)
    (compare : ∀ a, LocalComparison (G.pos a))
    (eq : ∀ i, ∃ w, Bar.d0 L₀ w =
      p ∘ ((h (Pi.single i 1)).val.1 ∘ e.φ) - p ∘ (h' (Pi.single i 1)).val.1) :
    Transfer.Joined I M M' := by
  have halign := Transfer.align_models K G nil projective ker act low surj compare
    model model' C.one C.two C.comm eq
  exact C.joined_scalar src dst kill kill' sim sim' criterion criterion' fix model model'
    halign good u v source target character vanish agreement

end Selmer.ExcisionTrace.Arrow.Fits

#print axioms Selmer.ExcisionTrace.Arrow.Fits.joined_of_trace
#print axioms Selmer.ExcisionTrace.Arrow.Fits.joined_scalar
#print axioms Selmer.ExcisionTrace.Arrow.Fits.joined_global
