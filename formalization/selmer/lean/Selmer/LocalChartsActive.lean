import Selmer.LocalCharts
import Selmer.Active

/-!
# Two-term charts at active places

Only the original embeddings and a local comparison with principal
cocycles need to be specified. The residual positive complex consists
of the images under the given coefficient reduction. Cup primitives
on the generators reduce along the scalar residue map.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousFibre.Chart
open Primitive Bar Boundary ResidualRows

variable {E k V W G : Type*} [CommRing E] [Field k] [StarRing E] [StarRing k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group G]
  {N : G → Filter G} {L : G →* Module.End E V} {L₀ : G →* Module.End k W}
  {f : Translation.Form E V} {f₀ : Translation.Form k W}
  {χ : G →* E} {χ₀ : G →* k} {p : V →+ W}

namespace Transition
variable (T : Transition p f χ f₀ χ₀ L L₀)

def image1 (X : Submodule E (G → V)) : Submodule k (G → W) where
  carrier := {y | ∃ x ∈ X, p ∘ x = y}
  zero_mem' := ⟨0,X.zero_mem,funext fun _ => map_zero p⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,X.add_mem hx hy,funext fun _ => map_add p _ _⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,rfl⟩
    obtain ⟨r,rfl⟩ := T.surj a
    exact ⟨r • x,X.smul_mem r hx,funext fun _ => T.smul r _⟩

variable (P : Positive L N) (trunc : P.u2 = ⊥)

def short : Positive L₀ N where
  u0 := T.image P.u0
  u1 := T.image1 P.u1
  u2 := ⊥
  u3 := ⊥
  lc1 := by
    rintro _ ⟨x,hx,rfl⟩ g
    exact (P.lc1 x hx g).mono fun _ e => congrArg p e
  lc2 := (Positive.silent L₀ N).lc2
  lc3 := (Positive.silent L₀ N).lc3
  low := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨d0 L x,P.low x hx,?_⟩
    funext g
    simp only [Function.comp_apply,d0,map_sub,T.act]
  mid := by
    rintro _ ⟨x,hx,rfl⟩
    have e := P.mid x hx
    rw [trunc,Submodule.mem_bot] at e
    apply (Submodule.mem_bot k).mpr
    funext g h
    have eq := congrArg p (congrFun (congrFun e g) h)
    simpa only [d1,Function.comp_apply,map_add,map_sub,T.act,Pi.zero_apply,map_zero] using eq
  high := (Positive.silent L₀ N).high

theorem short_low : LowTerms p P (T.short P trunc) :=
  ⟨T.onto_image P.u0,T.red P.u0,fun x hx => ⟨x,hx,rfl⟩⟩

theorem short_positive (I : Ideal E) : PositiveTerms p I P (T.short P trunc) where
  lift := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,fun _ => rfl⟩
  reduce := by
    intro x hx
    rw [trunc,Submodule.mem_bot] at hx
    rw [hx]
    exact (Submodule.mem_bot k).mpr (funext fun _ => funext fun _ => map_zero p)
  kernel z _ := by
    have h := (Submodule.mem_bot E).mp (trunc.le z.property)
    rw [show z = 0 from Subtype.ext h]
    exact Submodule.zero_mem _

theorem short_good (ex : ∀ x ∈ P.u1, ∀ y ∈ P.u1,
    ∃ b, LC₁ N b ∧ s1 χ b = cup11 f L x y) :
    (T.short P trunc).Good f₀ χ₀ := by
  refine Or.inr ⟨rfl,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  obtain ⟨b,hb,e⟩ := ex x hx y hy
  refine ⟨T.ρ ∘ b,fun g => (hb g).mono fun _ a => congrArg T.ρ a,?_⟩
  funext g h
  have he := congrArg T.ρ (congrFun (congrFun e g) h)
  simpa only [Function.comp_apply,s1,cup11,map_mul,map_sub,map_add,T.act,T.char,T.pair] using he

end Transition

section Short
variable (T : Transition p f χ f₀ χ₀ L L₀) (I : Ideal E)
  {A B : Type*} [AddCommGroup A] [Module E A] [AddCommGroup B] [Module E B]
  (a : A →ₗ[E] V) (b : B →ₗ[E] (G → V)) (δ : A →ₗ[E] B)
  (lc : ∀ y, LC₁ N (b y)) (chain : ∀ x, d0 L (a x) = b (δ x))
  (closed : ∀ y, d1 L (b y) = 0) [Module.Projective E A] [Module.Projective E B]
  (ha : Function.Injective a) (hb : Function.Injective b)
  (principal : ∀ x y, p ∘ b y = d0 L₀ x → ∃ z, p (a z) = x)

include ha hb principal in
def short (exactness : ∀ x y, ∃ z, LC₁ N z ∧ s1 χ z = cup11 f L (b x) (b y)) :
    Chart p I f χ f₀ χ₀ (Positive.short a b δ lc chain closed)
      (T.short (Positive.short a b δ lc chain closed) rfl) := by
  let P := Positive.short a b δ lc chain closed
  have c : LocalComparison (T.short P rfl) := by
    apply LocalComparison.of_primitive
    rintro x ⟨_,⟨y,rfl⟩,e⟩
    obtain ⟨z,h⟩ := principal x y e
    exact ⟨a z,⟨z,rfl⟩,h⟩
  have ex : ∀ x ∈ P.u1, ∀ y ∈ P.u1, ∃ z, LC₁ N z ∧ s1 χ z = cup11 f L x y := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact exactness x y
  exact truncated (Positive.short_terms a b δ lc chain closed ha hb)
    (Positive.short_good a b δ lc chain closed f χ exactness)
    (T.short_good P rfl ex) (T.short_positive P rfl I) (T.short_low P rfl) c rfl rfl rfl rfl

include ha hb principal in
/-- The divided, split, elementary and strictly orthogonal witnesses
all give compatible short charts. -/
def active {t : E} (half : t + t = 1)
    (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y) (act : LC₁ N L)
    (w : Active.LocalWitness N f L χ (fun y => b y)) :
    Chart p I f χ f₀ χ₀ (Positive.short a b δ lc chain closed)
      (T.short (Positive.short a b δ lc chain closed) rfl) :=
  short T I a b δ lc chain closed ha hb principal (w.exact sim act half)

omit [StarRing E] [StarRing k] [Module.Projective E A] [Module.Projective E B] in
theorem principal_of_detection (fixed : ∀ x, (∀ g, L₀ g x = x) → ∃ z, p (a z) = x)
    (detect : ∀ y, (∀ g, L₀ g = 1 → p (b y g) = 0) → ∀ g, p (b y g) = 0) :
    ∀ x y, p ∘ b y = d0 L₀ x → ∃ z, p (a z) = x := by
  intro x y e
  have van : ∀ g, p (b y g) = 0 := by
    apply detect
    intro g hg
    have h : p (b y g) = L₀ g x - x := congrFun e g
    rw [h,hg,Module.End.one_apply,sub_self]
  apply fixed
  intro g
  exact sub_eq_zero.mp ((congrFun e g).symm.trans (van g))

omit [StarRing E] [StarRing k] [Module.Projective E A] [Module.Projective E B] in
/-- The character is nonzero on an element acting trivially on the
residual representation. The adjustment may depend on the chosen lifts. -/
theorem principal_of_character (η : G → k) (v w : B → W)
    (formula : ∀ y g, p (b y g) = η g • v y + d0 L₀ (w y) g)
    (nonzero : ∃ g, L₀ g = 1 ∧ η g ≠ 0)
    (fixed : ∀ x, (∀ g, L₀ g x = x) → ∃ z, p (a z) = x)
    (adjust : ∀ y, v y = 0 → ∃ z, p (a z) = w y) :
    ∀ x y, p ∘ b y = d0 L₀ x → ∃ z, p (a z) = x := by
  intro x y e
  obtain ⟨g,hg,hη⟩ := nonzero
  have rel (h : G) : η h • v y + d0 L₀ (w y) h = d0 L₀ x h :=
    (formula y h).symm.trans (congrFun e h)
  have hv : v y = 0 := by
    have h := rel g
    simp only [d0,hg,Module.End.one_apply,sub_self,add_zero] at h
    exact (smul_eq_zero.mp h).resolve_left hη
  have hx : ∀ h, L₀ h (x - w y) = x - w y := by
    intro h
    have q := rel h
    rw [hv,smul_zero,zero_add] at q
    have z : ResidualRows.principal L₀ (x - w y) h = 0 := by
      rw [map_sub,Pi.sub_apply,sub_eq_zero]
      exact q.symm
    exact sub_eq_zero.mp z
  obtain ⟨u,hu⟩ := fixed _ hx
  obtain ⟨z,hz⟩ := adjust y hv
  exact ⟨u+z,by rw [map_add,map_add,hu,hz,sub_add_cancel]⟩

include ha hb principal in
/-- Only a witness for a finite basis of the degree-one term is needed. -/
def active_basis {t : E} (half : t + t = 1)
    (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y) (act : LC₁ N L)
    {J : Type*} [Fintype J] (e : Basis J E B)
    (w : Active.LocalWitness N f L χ (fun j => b (e j))) :
    Chart p I f χ f₀ χ₀ (Positive.short a b δ lc chain closed)
      (T.short (Positive.short a b δ lc chain closed) rfl) := by
  have he := (w.exact sim act half).extend (fun y j => e.repr y j)
  have eq : Active.mix (fun j => b (e j)) (fun y j => e.repr y j) = fun y => b y := by
    funext y g
    have h := congrArg b (e.sum_repr y)
    rw [map_sum] at h
    have hg := congrFun h g
    simpa only [Active.mix,Finset.sum_apply,map_smul,Pi.smul_apply] using hg
  rw [eq] at he
  exact short T I a b δ lc chain closed ha hb principal he

end Short
end Selmer.ContinuousFibre.Chart

#print axioms Selmer.ContinuousFibre.Chart.short
#print axioms Selmer.ContinuousFibre.Chart.active
#print axioms Selmer.ContinuousFibre.Chart.active_basis
#print axioms Selmer.ContinuousFibre.Chart.principal_of_detection
#print axioms Selmer.ContinuousFibre.Chart.principal_of_character
