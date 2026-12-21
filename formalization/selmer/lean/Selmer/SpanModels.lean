import Selmer.SpanTransfer

/-!
# Comparing the two endpoint models of an excision span

The source and target carry their own minimal presentations. The
intermediate diagram only supplies continuous cochains and a section.
Neither a presentation nor an independent scalar trace or duality
statement is required on it.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace.SpanSection
open Matrix Reduction Filter Boundary Subcomplex ContinuousFibre ScalarRealization.Compact
open ResidualRows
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

variable {C : q.Fits F K} (J : SpanSection C) (P : r.Fits F H)
  [StarRing E] [Finite E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {k : Type*} [Field k] [Algebra k E] [FiniteDimensional k E]
  [Fintype S₁] [Fintype S₂] {I : Ideal E} {t : E}
  {f : Translation.Form E V} {χ : Γ →* k}
  (sim : ∀ g a b, f.pair (L g a) (L g b) = twist E χ g * f.pair a b)
  (good : ∀ v, (F.pos v).Good f ((twist E χ).comp (A.loc v)))
  (van : Vanishing χ N)
  (u : ScalarRealization.Data B (χ.comp q.φ) N₁ O₁)
  (v : ScalarRealization.Data D (χ.comp r.φ) N₂ O₂)
  (agree : q.EqualSum (O := O) r u v)
  {P₁ P₂ : Type*} [AddCommGroup P₁] [AddCommGroup P₂] [Module E P₁] [Module E P₂]
  {C₁ : ℕ → Type*} [∀ i, AddCommGroup (C₁ i)] [∀ i, Module E (C₁ i)]
  {C₂ : ℕ → Type*} [∀ i, AddCommGroup (C₂ i)] [∀ i, Module E (C₂ i)]
  {g₁ : K.Y →ₗ[E] C₁ 0} {g₂ : H.Y →ₗ[E] C₂ 0}
  {d₁ : ∀ i, C₁ i →ₗ[E] C₁ (i+1)} {d₂ : ∀ i, C₂ i →ₗ[E] C₂ (i+1)}
  {j₁ : P₁ →ₗ[E] C₁ 0} {j₂ : P₂ →ₗ[E] C₂ 0}
  {M₁ M₂ : Matrix ι ι E}
  {T : Tail.Model K.differential₀ K.differential₁ g₁ d₁ j₁ (Reduction.action M₁)}
  {U : Tail.Model H.differential₀ H.differential₁ g₂ d₂ j₂ (Reduction.action M₂)}
  {h₁ : (ι → E) →ₗ[E] K.X} {h₂ : (ι → E) →ₗ[E] H.X}
  {χ₁ : Γ₁ →* E} {χ₂ : Γ₂ →* E}
  {tr₁ : B.Top E →ₗ[E] E} {tr₂ : D.Top E →ₗ[E] E}
  (src : Admissible B L₁ K.X K.Y K.B f χ₁ N₁ O₁)
  (dst : Admissible D L₂ H.X H.Y H.B f χ₂ N₂ O₂)
  (kill₁ : Descends B χ₁ tr₁ N₁ O₁) (kill₂ : Descends D χ₂ tr₂ N₂ O₂)
  (sim₁ : ∀ g x y, f.pair (L₁ g x) (L₁ g y) = χ₁ g * f.pair x y)
  (sim₂ : ∀ g x y, f.pair (L₂ g x) (L₂ g y) = χ₂ g * f.pair x y)
  (source : ∀ z, tr₁ z = u.trace E z) (target : ∀ z, tr₂ z = v.trace E z)
  (criterion₁ : ∀ y, g₁ y = 0 ↔ upper B L₁ y.val = 0)
  (criterion₂ : ∀ y, g₂ y = 0 ↔ upper D L₂ y.val = 0)
  (fix : ∀ a, Ideal.Quotient.mk I (star a) = Ideal.Quotient.mk I a)
  (model₁ : Presentation.IsPresentation I t h₁ (src.evaluated kill₁ sim₁ K.stable).cups T)
  (model₂ : Presentation.IsPresentation I t h₂ (dst.evaluated kill₂ sim₂ H.stable).cups U)

include sim good van agree source target criterion₁ criterion₂ fix model₁ model₂

set_option maxHeartbeats 650000 in
/-- The zigzag between presentations is witnessed by a single edge.
The two contractions enter only through the endpoint presentations. -/
theorem joined (align : ∀ i, ∃ w,
    J.forward P (h₁ (Pi.single i 1)) - (h₂ (Pi.single i 1) + H.differential₀ w) ∈
      I • (⊤ : Submodule E H.X)) :
    Transfer.Joined I M₁ M₂ := by
  have hs : ∀ a ∈ I, star a ∈ I := by
    intro a ha
    rw [← Ideal.Quotient.eq_zero_iff_mem,fix,Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  have hK := src.inputs kill₁ sim₁ (stable := K.stable) criterion₁
  have hH := dst.inputs kill₂ sim₂ (stable := H.stable) criterion₂
  refine Transfer.of_presentations model₁ model₂ (J.forward P) (J.second P) align fix
    (J.middle P) (J.closed P criterion₁ criterion₂) ?_ ?_ ?_ ?_
  · exact fun _ _ hx hy => BarSymmetry.residual_skew hK fix hx hy
  · exact fun _ _ hx hy => BarSymmetry.residual_skew hH fix hx hy
  · exact BarSymmetry.boundary (C := C₂) hH (dst.bottomInputs kill₂ sim₂ (low := H.low))
  · intro x y hx hy
    change Ideal.Quotient.mk I (tr₂ (RawFibre.left D f L₂
      (J.second P y).val (J.forward P x).val)) =
      Ideal.Quotient.mk I (tr₁ (RawFibre.left B f L₁ y.val x.val))
    rw [source,target]
    exact J.isometry P sim good van u v agree hs x y hx ((criterion₁ y).mp hy)


variable {Z : Type*} [AddCommGroup Z] [Module k Z] {L₀ : Γ₂ →* Module.End k Z}
  (G : Diagram D L₀ N₂ O₂) {p : V →+ Z} [I.IsMaximal] {n : ℕ}

set_option maxHeartbeats 800000 in
/-- Matching global residual classes suffices. In particular no relation
between chosen positive lifts or local correction cochains is needed. -/
theorem joined_global
    (nil : I ^ n = ⊥) (projective : ∀ a, (H.pos a).Terms)
    (ker : ∀ x, p x = 0 ↔ x ∈ I • (⊤ : Submodule E V))
    (act : ∀ g x, p (L₂ g x) = L₀ g (p x))
    (low : ∀ a, LowTerms p (H.pos a) (G.pos a)) (surj : Function.Surjective p)
    (compare : ∀ a, LocalComparison (G.pos a))
    (eq : ∀ i, ∃ w, Bar.d0 L₀ w = p ∘ (J.forward P (h₁ (Pi.single i 1))).val.1 -
      p ∘ (h₂ (Pi.single i 1)).val.1) :
    Transfer.Joined I M₁ M₂ := by
  have halign := Transfer.align_models H G nil projective ker act low surj compare
    model₁ model₂ (J.forward P) (J.second P) (J.middle P) eq
  exact J.joined P sim good van u v agree src dst kill₁ kill₂ sim₁ sim₂ source target
    criterion₁ criterion₂ fix model₁ model₂ halign

end Selmer.ExcisionTrace.SpanSection

#print axioms Selmer.ExcisionTrace.SpanSection.joined
#print axioms Selmer.ExcisionTrace.SpanSection.joined_global
