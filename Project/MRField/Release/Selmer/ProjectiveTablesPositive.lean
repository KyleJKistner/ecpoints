import MRField.Release.Selmer.ProjectiveTablesSocle
import MRField.Release.Selmer.RowsDiagram

/-!
# Positive-term reduction for the continuous fibre diagram

At an ordinary place one checks the coefficient map on the two lines.
At a short place one only needs a lift of the degree-one generators.
For arbitrary projective local degree-two terms the coefficient kernel
criterion already implies the kernel criterion on those terms.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualRows.PositiveTerms
open Primitive Bar ContinuousFibre ProjectiveTables

variable {E k V W G : Type*} [CommRing E] [Field k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group G]
  {L : G →* Module.End E V} {L₀ : G →* Module.End k W} {N : G → Filter G}
  {p : V →+ W} {m : Ideal E} {n : ℕ}

theorem of_projective [Finite E] [m.IsMaximal] (hn : m ^ n = ⊥)
    (hker : ∀ a, p a = 0 → a ∈ m • (⊤ : Submodule E V))
    {P : Positive L N} {Q : Positive L₀ N} [Module.Projective E P.u2]
    (lift : ∀ x ∈ Q.u1, ∃ a ∈ P.u1, ∀ g, p (a g) = x g)
    (reduce : ∀ z ∈ P.u2, (fun g h => p (z g h)) ∈ Q.u2) :
    PositiveTerms p m P Q := by
  refine ⟨lift,reduce,?_⟩
  intro z hz
  rw [submodule_mem hn]
  exact (fun_mem m _).mpr fun g => (fun_mem m _).mpr fun h => hker _ (hz g h)

theorem ordinary [Finite E] [m.IsMaximal] (hn : m ^ n = ⊥)
    (hker : ∀ a, p a = 0 → a ∈ m • (⊤ : Submodule E V))
    (mul : MulCont N) (act : LC₁ N L) (act₀ : LC₁ N L₀)
    (U : Submodule E V) (U₀ : Submodule k W)
    (stable : ∀ g w, w ∈ U → L g w ∈ U) (stable₀ : ∀ g w, w ∈ U₀ → L₀ g w ∈ U₀)
    [Module.Projective E U]
    (red : ∀ a ∈ U, p a ∈ U₀) (onto : ∀ w ∈ U₀, ∃ a ∈ U, p a = w) :
    PositiveTerms p m (Positive.ordinary mul act U stable)
      (Positive.ordinary mul act₀ U₀ stable₀) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    let f (a : U) : U₀ := ⟨p a.val,red _ a.property⟩
    have hf : Function.Surjective f := by
      intro w
      obtain ⟨a,ha,e⟩ := onto _ w.property
      exact ⟨⟨a,ha⟩,Subtype.ext e⟩
    let x₀ := (values1Iso U₀ N).symm ⟨x,hx⟩
    obtain ⟨a,ha,e⟩ := c1_lift hf (show LC₁ N x₀.val from x₀.property)
    let u := values1Iso U N ⟨a,ha⟩
    exact ⟨u.val,u.property,fun g => congrArg Subtype.val (e g)⟩
  · intro z hz
    change z ∈ values2 U N at hz
    refine ⟨?_,fun g h => red _ (hz.2 g h)⟩
    intro g h
    obtain ⟨P,hP,Q,hQ,e⟩ := hz.1 g h
    exact ⟨P,hP,Q,hQ,fun i hi j hj => congrArg p (e i hi j hj)⟩
  · intro z hz
    change z ∈ m • (⊤ : Submodule E (values2 U N))
    erw [equiv_mem m (values2Iso U N), c2_mem]
    intro g h
    rw [submodule_mem hn]
    exact hker _ (hz g h)

theorem silent (p : V →+ W) (I : Ideal E) (L : G →* Module.End E V)
    (L₀ : G →* Module.End k W) (N : G → Filter G) :
    PositiveTerms p I (Positive.silent L N) (Positive.silent L₀ N) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [(Submodule.mem_bot k).mp hx]
    exact ⟨0,Submodule.zero_mem _, fun _ => map_zero p⟩
  · intro z hz
    rw [(Submodule.mem_bot E).mp hz]
    exact (Submodule.mem_bot k).mpr (funext fun _ => funext fun _ => map_zero p)
  · intro z _
    have e : z = 0 := Subtype.ext ((Submodule.mem_bot E).mp z.property)
    rw [e]
    exact Submodule.zero_mem _

theorem short (p : V →+ W) (I : Ideal E)
    {P Q P₀ Q₀ : Type*} [AddCommGroup P] [Module E P] [AddCommGroup Q] [Module E Q]
    [AddCommGroup P₀] [Module k P₀] [AddCommGroup Q₀] [Module k Q₀]
    (a : P →ₗ[E] V) (b : Q →ₗ[E] (G → V)) (δ : P →ₗ[E] Q)
    (lc : ∀ y, LC₁ N (b y)) (chain : ∀ x, d0 L (a x) = b (δ x))
    (closed : ∀ y, d1 L (b y) = 0)
    (a₀ : P₀ →ₗ[k] W) (b₀ : Q₀ →ₗ[k] (G → W)) (δ₀ : P₀ →ₗ[k] Q₀)
    (lc₀ : ∀ y, LC₁ N (b₀ y)) (chain₀ : ∀ x, d0 L₀ (a₀ x) = b₀ (δ₀ x))
    (closed₀ : ∀ y, d1 L₀ (b₀ y) = 0)
    (onto : ∀ y₀, ∃ y, ∀ g, p (b y g) = b₀ y₀ g) :
    PositiveTerms p I (Positive.short a b δ lc chain closed)
      (Positive.short a₀ b₀ δ₀ lc₀ chain₀ closed₀) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨y₀,rfl⟩
    obtain ⟨y,e⟩ := onto y₀
    exact ⟨b y,⟨y,rfl⟩,e⟩
  · intro z hz
    rw [(Submodule.mem_bot E).mp hz]
    exact (Submodule.mem_bot k).mpr (funext fun _ => funext fun _ => map_zero p)
  · intro z _
    have e : z = 0 := Subtype.ext ((Submodule.mem_bot E).mp z.property)
    rw [e]
    exact Submodule.zero_mem _

end Selmer.ResidualRows.PositiveTerms

#print axioms Selmer.ResidualRows.PositiveTerms.of_projective
#print axioms Selmer.ResidualRows.PositiveTerms.ordinary
#print axioms Selmer.ResidualRows.PositiveTerms.short
#print axioms Selmer.ResidualRows.PositiveTerms.silent
