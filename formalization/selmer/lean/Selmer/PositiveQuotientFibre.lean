import Selmer.PositiveQuotient
import Selmer.FibreQuotient
import Selmer.ContinuousFibreProjective

/-!
# Descent inside positive continuous cochains

Splittings are taken in the continuous ambient modules, not in all
set-theoretic functions. Degreewise equalities give the local input
for the coefficient maps on the actual Selmer fibre.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.PositiveQuotient
open Module ProjectiveTables ContinuousFibre Primitive Bar

variable {B S G V W ι : Type*} [CommRing B] [CommRing S]
  [AddCommGroup V] [Module B V] [AddCommGroup W] [Module S W]
  {N : G → Filter G} {ρ : V →+ W} {I : Ideal B}

section Cochains

variable [Finite B]

theorem Descent.one {U : Submodule B (G → V)} {T : Submodule S (G → W)}
    (lc : U ≤ c1 B V N) (s : Split (Submodule.inclusion lc))
    (ker : ∀ v, ρ v = 0 ↔ v ∈ I • (⊤ : Submodule B V))
    (im : ∀ y, y ∈ T ↔ ∃ x ∈ U, ρ.compLeft G x = y) :
    Descent (ρ.compLeft G) I U T := by
  refine ⟨im, fun x => ?_⟩
  rw [s.mem I x,c1_mem]
  exact ⟨fun h g => (ker _).mp (congrFun h g),fun h => funext fun g => (ker _).mpr (h g)⟩

theorem Descent.two {U : Submodule B (G → G → V)} {T : Submodule S (G → G → W)}
    (lc : U ≤ c2 B V N) (s : Split (Submodule.inclusion lc))
    (ker : ∀ v, ρ v = 0 ↔ v ∈ I • (⊤ : Submodule B V))
    (im : ∀ y, y ∈ T ↔ ∃ x ∈ U, (ρ.compLeft G).compLeft G x = y) :
    Descent ((ρ.compLeft G).compLeft G) I U T := by
  refine ⟨im, fun x => ?_⟩
  rw [s.mem I x,c2_mem]
  exact ⟨fun h g j => (ker _).mp (congrFun (congrFun h g) j),
    fun h => funext fun g => funext fun j => (ker _).mpr (h g j)⟩

end Cochains

variable [Group G] {L : G →* Module.End B V} {L' : G →* Module.End S W}
  {P : Positive L N} {Q : Positive L' N}

/-- Descent in the three positive degrees appearing in the fibre through H². -/
structure Terms (ρ : V →+ W) (I : Ideal B) (P : Positive L N) (Q : Positive L' N) : Prop where
  zero : Descent ρ I P.u0 Q.u0
  one : Descent (ρ.compLeft G) I P.u1 Q.u1
  two : Descent ((ρ.compLeft G).compLeft G) I P.u2 Q.u2

theorem Terms.toFibre (h : Terms ρ I P Q) : FibreQuotient.PositiveTerms P Q I ρ where
  reduce₀ x hx := (h.zero.image _).mpr ⟨x,hx,rfl⟩
  lift₀ x := (h.zero.image x).mp
  kernel₀ x := (h.zero.kernel x).mp
  reduce₁ x hx := (h.one.image _).mpr ⟨x,hx,rfl⟩
  lift₁ x hx := by
    obtain ⟨a,ha,e⟩ := (h.one.image x).mp hx
    exact ⟨a,ha,congrFun e⟩
  kernel₁ x hx := (h.one.kernel x).mp (funext hx)
  reduce₂ x hx := (h.two.image _).mpr ⟨x,hx,rfl⟩
  lift₂ x hx := by
    obtain ⟨a,ha,e⟩ := (h.two.image x).mp hx
    exact ⟨a,ha,fun g => congrFun (congrFun e g)⟩
  kernel₂ x hx := (h.two.kernel x).mp (funext fun g => funext (hx g))

theorem Terms.silent (ρ : V →+ W) (I : Ideal B) (L : G →* Module.End B V)
    (L' : G →* Module.End S W) (N : G → Filter G) :
    Terms ρ I (Positive.silent L N) (Positive.silent L' N) :=
  ⟨Descent.bot _ _,Descent.bot _ _,Descent.bot _ _⟩

/-- The generators need not be bases or finite families. -/
theorem Terms.of_span [Finite B] {φ : B →+* S} (onto : Function.Surjective φ)
    (ρ : V →+ W) (smul : ∀ a v, ρ (a • v) = φ a • ρ v)
    (ker : ∀ v, ρ v = 0 ↔ v ∈ RingHom.ker φ • (⊤ : Submodule B V))
    (s₀ : Split P.u0.subtype)
    (s₁ : Split (Submodule.inclusion (show P.u1 ≤ c1 B V N from fun _ => P.lc1 _)))
    (s₂ : Split (Submodule.inclusion (show P.u2 ≤ c2 B V N from fun _ => P.lc2 _)))
    {J K : Type*} (a : ι → V) (b : J → G → V) (c : K → G → G → V)
    (g₀ : Submodule.span B (Set.range a) = P.u0)
    (g₁ : Submodule.span B (Set.range b) = P.u1)
    (g₂ : Submodule.span B (Set.range c) = P.u2)
    (t₀ : Submodule.span S (Set.range (fun i => ρ (a i))) = Q.u0)
    (t₁ : Submodule.span S (Set.range (fun i g => ρ (b i g))) = Q.u1)
    (t₂ : Submodule.span S (Set.range (fun i g h => ρ (c i g h))) = Q.u2) :
    Terms ρ (RingHom.ker φ) P Q := by
  refine ⟨Descent.of_span onto ρ smul ker s₀ a g₀ t₀,
    Descent.one _ s₁ ker ?_, Descent.two _ s₂ ker ?_⟩
  · exact image_of_span onto (ρ.compLeft G) (fun r x => funext fun g => smul r (x g)) b g₁ t₁
  · exact image_of_span onto ((ρ.compLeft G).compLeft G)
      (fun r x => funext fun g => funext fun h => smul r (x g h)) c g₂ t₂

section Ordinary
variable {U : Submodule B V} {T : Submodule S W}

def Descent.coeff (d : Descent ρ I U T) (x : U) : T :=
  ⟨ρ x.val, (d.image _).mpr ⟨x.val,x.property,rfl⟩⟩

theorem Descent.surjective (d : Descent ρ I U T) : Function.Surjective d.coeff := by
  intro y
  obtain ⟨x,hx,e⟩ := (d.image _).mp y.property
  exact ⟨⟨x,hx⟩,Subtype.ext e⟩

/-- Lifting locally constant cochains along the coefficient line preserves
the given neighborhoods. Ideal membership is tested in the line itself. -/
theorem Terms.ordinary [Finite B] (d : Descent ρ I U T)
    (mul : MulCont N) (act : LC₁ N L) (act' : LC₁ N L')
    (stable : ∀ g w, w ∈ U → L g w ∈ U) (stable' : ∀ g w, w ∈ T → L' g w ∈ T) :
    Terms ρ I (Positive.ordinary mul act U stable) (Positive.ordinary mul act' T stable') := by
  refine ⟨d,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro y
    constructor
    · intro hy
      let z := (values1Iso T N).symm ⟨y,hy⟩
      obtain ⟨x,hx,e⟩ := c1_lift d.surjective (show LC₁ N z.val from z.property)
      let a := values1Iso U N ⟨x,hx⟩
      exact ⟨a.val,a.property,funext fun g => congrArg Subtype.val (e g)⟩
    · rintro ⟨x,hx,rfl⟩
      change x ∈ values1 U N at hx
      exact ⟨fun g => (hx.1 g).mono fun _ e => congrArg ρ e,
        fun g => (d.image _).mpr ⟨_,hx.2 g,rfl⟩⟩
  · intro x
    change _ ↔ x ∈ I • (⊤ : Submodule B (values1 U N))
    rw [equiv_mem I (values1Iso U N),c1_mem]
    exact ⟨fun h g => (d.kernel _).mp (congrFun h g),
      fun h => funext fun g => (d.kernel _).mpr (h g)⟩
  · intro y
    constructor
    · intro hy
      let z := (values2Iso T N).symm ⟨y,hy⟩
      obtain ⟨x,hx,e⟩ := c2_lift d.surjective (show LC₂ N z.val from z.property)
      let a := values2Iso U N ⟨x,hx⟩
      exact ⟨a.val,a.property,funext fun g => funext fun h => congrArg Subtype.val (e g h)⟩
    · rintro ⟨x,hx,rfl⟩
      change x ∈ values2 U N at hx
      refine ⟨?_,fun g h => (d.image _).mpr ⟨_,hx.2 g h,rfl⟩⟩
      intro g h
      obtain ⟨A,hA,C,hC,e⟩ := hx.1 g h
      exact ⟨A,hA,C,hC,fun i hi j hj => congrArg ρ (e i hi j hj)⟩
  · intro x
    change _ ↔ x ∈ I • (⊤ : Submodule B (values2 U N))
    rw [equiv_mem I (values2Iso U N),c2_mem]
    exact ⟨fun h g j => (d.kernel _).mp (congrFun (congrFun h g) j),
      fun h => funext fun g => funext fun j => (d.kernel _).mpr (h g j)⟩

end Ordinary

end Selmer.PositiveQuotient

#print axioms Selmer.PositiveQuotient.Terms.toFibre
#print axioms Selmer.PositiveQuotient.Terms.silent
#print axioms Selmer.PositiveQuotient.Terms.of_span
#print axioms Selmer.PositiveQuotient.Terms.ordinary
