import MRField.Release.Selmer.RowsLow
import MRField.Release.Selmer.ProjectiveTablesPositive

/-!
# Low-degree local compatibility

The degree zero and degree one conditions reduce to the coefficient line
at an ordinary place, or to the two embedding maps at a short place.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualRows.LowTerms
open Primitive Bar ContinuousFibre

variable {E k V W G : Type*} [CommRing E] [Field k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group G]
  {L : G →* Module.End E V} {L₀ : G →* Module.End k W} {N : G → Filter G}
  {p : V →+ W}

theorem ordinary (mul : MulCont N) (act : LC₁ N L) (act₀ : LC₁ N L₀)
    (U : Submodule E V) (U₀ : Submodule k W)
    (stable : ∀ g w, w ∈ U → L g w ∈ U) (stable₀ : ∀ g w, w ∈ U₀ → L₀ g w ∈ U₀)
    (red : ∀ a ∈ U, p a ∈ U₀) (onto : ∀ w ∈ U₀, ∃ a ∈ U, p a = w) :
    LowTerms p (Positive.ordinary mul act U stable)
      (Positive.ordinary mul act₀ U₀ stable₀) := by
  refine ⟨onto,red,?_⟩
  intro a ha
  change a ∈ values1 U N at ha
  exact ⟨fun g => (ha.1 g).mono fun _ e => congrArg p e, fun g => red _ (ha.2 g)⟩

theorem silent (p : V →+ W) (L : G →* Module.End E V)
    (L₀ : G →* Module.End k W) (N : G → Filter G) :
    LowTerms p (Positive.silent L N) (Positive.silent L₀ N) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [(Submodule.mem_bot k).mp hx]
    exact ⟨0,Submodule.zero_mem _,map_zero p⟩
  · intro x hx
    rw [(Submodule.mem_bot E).mp hx]
    exact (Submodule.mem_bot k).mpr (map_zero p)
  · intro z hz
    rw [(Submodule.mem_bot E).mp hz]
    exact (Submodule.mem_bot k).mpr (funext fun _ => map_zero p)

theorem short (p : V →+ W)
    {P Q P₀ Q₀ : Type*} [AddCommGroup P] [Module E P] [AddCommGroup Q] [Module E Q]
    [AddCommGroup P₀] [Module k P₀] [AddCommGroup Q₀] [Module k Q₀]
    (a : P →ₗ[E] V) (b : Q →ₗ[E] (G → V)) (δ : P →ₗ[E] Q)
    (lc : ∀ y, LC₁ N (b y)) (chain : ∀ x, d0 L (a x) = b (δ x))
    (closed : ∀ y, d1 L (b y) = 0)
    (a₀ : P₀ →ₗ[k] W) (b₀ : Q₀ →ₗ[k] (G → W)) (δ₀ : P₀ →ₗ[k] Q₀)
    (lc₀ : ∀ y, LC₁ N (b₀ y)) (chain₀ : ∀ x, d0 L₀ (a₀ x) = b₀ (δ₀ x))
    (closed₀ : ∀ y, d1 L₀ (b₀ y) = 0)
    (onto : ∀ x₀, ∃ x, p (a x) = a₀ x₀)
    (red : ∀ x, ∃ x₀, p (a x) = a₀ x₀)
    (red₁ : ∀ y, ∃ y₀, ∀ g, p (b y g) = b₀ y₀ g) :
    LowTerms p (Positive.short a b δ lc chain closed)
      (Positive.short a₀ b₀ δ₀ lc₀ chain₀ closed₀) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x₀,rfl⟩
    obtain ⟨x,e⟩ := onto x₀
    exact ⟨a x,⟨x,rfl⟩,e⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨x₀,e⟩ := red x
    exact ⟨x₀,e.symm⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨y₀,e⟩ := red₁ y
    exact ⟨y₀,(funext e).symm⟩

end Selmer.ResidualRows.LowTerms

#print axioms Selmer.ResidualRows.LowTerms.ordinary
#print axioms Selmer.ResidualRows.LowTerms.short
#print axioms Selmer.ResidualRows.LowTerms.silent
