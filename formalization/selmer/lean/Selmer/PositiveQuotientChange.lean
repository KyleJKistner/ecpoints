import Selmer.PositiveQuotientShort
import Selmer.QuotientKernel

/-!
# Retractions on the specialized positive terms

A source retraction respects every ideal filtration. Consequently it
descends to a retraction over the target ring. The same kernel formulas
apply to the ambient locally constant cochains as to the positive terms.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.PositiveQuotient
open Module ContinuousFibre Primitive ProjectiveTables QuotientKernel

variable {B S V W X Y G : Type*} [CommRing B] [CommRing S]
  [AddCommGroup V] [Module B V] [AddCommGroup W] [Module S W]
  [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module S Y]
  {N : G → Filter G} {φ : B →+* S} {ρ : V →+ W} {I : Ideal B}

theorem Split.descend {q : X →+ Y} {f : X →ₗ[B] V} {g : Y →ₗ[S] W}
    (s : Split f) (onto : Function.Surjective φ)
    (hq : IsQuotient φ q) (hρ : IsQuotient φ ρ)
    (square : ∀ x, ρ (f x) = g (q x)) : Split g := by
  obtain ⟨r,hr⟩ := s
  refine ⟨QuotientKernel.descend onto hρ hq r,LinearMap.ext ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hq.surj y
  have e : r (f x) = x := LinearMap.congr_fun hr x
  rw [LinearMap.comp_apply,← square,descend_apply,e,LinearMap.id_apply]

variable {U C : Submodule B V} {T E : Submodule S W}

def Descent.map (d : Descent ρ I U T) : U →+ T where
  toFun := d.coeff
  map_zero' := Subtype.ext (map_zero ρ)
  map_add' x y := Subtype.ext (map_add ρ x.val y.val)

theorem Descent.isQuotient (d : Descent ρ (RingHom.ker φ) U T)
    (smul : ∀ r v, ρ (r • v) = φ r • ρ v) :
    IsQuotient φ d.map where
  surj := d.surjective
  smul r x := Subtype.ext (smul r x.val)
  kernel x := (show d.map x = 0 ↔ ρ x.val = 0 from
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩).trans (d.kernel x)

theorem Descent.split (d : Descent ρ (RingHom.ker φ) U T)
    (onto : Function.Surjective φ) (hρ : IsQuotient φ ρ) (s : Split U.subtype) :
    Split T.subtype :=
  s.descend onto (d.isQuotient hρ.smul) hρ (fun _ => rfl)

theorem Descent.split_inclusion (d : Descent ρ (RingHom.ker φ) U T)
    (ambient : Descent ρ (RingHom.ker φ) C E)
    (onto : Function.Surjective φ) (smul : ∀ r v, ρ (r • v) = φ r • ρ v)
    {h : U ≤ C} (s : Split (Submodule.inclusion h)) (h' : T ≤ E) :
    Split (Submodule.inclusion h') :=
  s.descend onto (d.isQuotient smul) (ambient.isQuotient smul) (fun _ => rfl)

variable [Finite B]

theorem ambient_one (hρ : IsQuotient φ ρ) (N : G → Filter G) :
    Descent (ρ.compLeft G) (RingHom.ker φ) (c1 B V N) (c1 S W N) := by
  refine Descent.one le_rfl ⟨LinearMap.id,LinearMap.ext fun _ => rfl⟩ hρ.kernel ?_
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,e⟩ := c1_lift hρ.surj (show LC₁ N y from hy)
    exact ⟨x,hx,funext e⟩
  · rintro ⟨x,hx,rfl⟩
    exact fun g => (hx g).mono fun _ e => congrArg ρ e

theorem ambient_two (hρ : IsQuotient φ ρ) (N : G → Filter G) :
    Descent ((ρ.compLeft G).compLeft G) (RingHom.ker φ) (c2 B V N) (c2 S W N) := by
  refine Descent.two le_rfl ⟨LinearMap.id,LinearMap.ext fun _ => rfl⟩ hρ.kernel ?_
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,e⟩ := c2_lift hρ.surj (show LC₂ N y from hy)
    exact ⟨x,hx,funext fun g => funext (e g)⟩
  · rintro ⟨x,hx,rfl⟩ g h
    obtain ⟨A,hA,C,hC,e⟩ := hx g h
    exact ⟨A,hA,C,hC,fun i hi j hj => congrArg ρ (e i hi j hj)⟩

variable [Group G] {L : G →* Module.End B V} {L' : G →* Module.End S W}
  {P : Positive L N} {Q : Positive L' N}

def SplitTerms (P : Positive L N) : Prop :=
  Split P.u0.subtype ∧
  Split (Submodule.inclusion (show P.u1 ≤ c1 B V N from fun _ => P.lc1 _)) ∧
  Split (Submodule.inclusion (show P.u2 ≤ c2 B V N from fun _ => P.lc2 _))

theorem Terms.split (d : Terms ρ (RingHom.ker φ) P Q) (onto : Function.Surjective φ)
    (hρ : IsQuotient φ ρ) (s : SplitTerms P) : SplitTerms Q :=
  ⟨d.zero.split onto hρ s.1,
    d.one.split_inclusion (ambient_one hρ N) onto
      (fun r x => funext fun g => hρ.smul r (x g)) s.2.1 _,
    d.two.split_inclusion (ambient_two hρ N) onto
      (fun r x => funext fun g => funext fun h => hρ.smul r (x g h)) s.2.2 _⟩

omit [Finite B] in
theorem Split.of_subsingleton [Subsingleton X] (f : X →ₗ[B] V) : Split f :=
  ⟨0,LinearMap.ext fun _ => Subsingleton.elim _ _⟩

omit [Finite B] in
theorem SplitTerms.silent (L : G →* Module.End B V) (N : G → Filter G) :
    SplitTerms (Positive.silent L N) := by
  unfold SplitTerms Positive.silent
  exact ⟨Split.of_subsingleton _,Split.of_subsingleton _,Split.of_subsingleton _⟩

omit [Finite B] in
theorem SplitTerms.ordinary (s : Split U.subtype)
    (mul : MulCont N) (act : LC₁ N L) (stable : ∀ g w, w ∈ U → L g w ∈ U) :
    SplitTerms (Positive.ordinary mul act U stable) := by
  refine ⟨s,?_⟩
  obtain ⟨r,hr⟩ := s
  have fixes (x : V) (hx : x ∈ U) : (r x).val = x :=
    congrArg Subtype.val (LinearMap.congr_fun hr (⟨x,hx⟩ : U))
  let r₁ : c1 B V N →ₗ[B] c1 B U N :=
    { toFun := fun x => ⟨fun g => r (x.val g),
        fun g => (x.property g).mono fun _ h => congrArg r h⟩
      map_add' := fun x y => Subtype.ext (funext fun g => map_add r (x.val g) (y.val g))
      map_smul' := fun a x => Subtype.ext (funext fun g => map_smul r a (x.val g)) }
  let r₂ : c2 B V N →ₗ[B] c2 B U N :=
    { toFun := fun x => ⟨fun g h => r (x.val g h), by
        intro g h
        obtain ⟨A,hA,C,hC,e⟩ := x.property g h
        exact ⟨A,hA,C,hC,fun i hi j hj => congrArg r (e i hi j hj)⟩⟩
      map_add' := fun x y =>
        Subtype.ext (funext fun g => funext fun h => map_add r (x.val g h) (y.val g h))
      map_smul' := fun a x =>
        Subtype.ext (funext fun g => funext fun h => map_smul r a (x.val g h)) }
  exact ⟨⟨(values1Iso U N).toLinearMap ∘ₗ r₁,
      LinearMap.ext fun x => Subtype.ext (funext fun g => fixes _ (x.property.2 g))⟩,
    ⟨(values2Iso U N).toLinearMap ∘ₗ r₂,
      LinearMap.ext fun x => Subtype.ext (funext fun g => funext fun h =>
        fixes _ (x.property.2 g h))⟩⟩

open Bar in
theorem SplitTerms.short {k D M H ι J : Type*} [Field k] [AddCommGroup D] [Module k D]
    [AddCommGroup M] [Module B M] [AddCommGroup H] [Module B H]
    [Module.Free B V] [Module.Finite B V] {π : B →+* k} {n : ℕ}
    (res : Function.Surjective π) (nil : RingHom.ker π ^ n = ⊥)
    (p : V →+ D) (ps : ∀ a v, p (a • v) = π a • p v)
    (e : Basis ι B M) (u : Basis J B H)
    (a : M →ₗ[B] V) (b : H →ₗ[B] (G → V)) (δ : M →ₗ[B] H)
    (lc : ∀ y, LC₁ N (b y)) (chain : ∀ x, d0 L (a x) = b (δ x))
    (closed : ∀ y, d1 L (b y) = 0)
    (ind₀ : LinearIndependent k (fun i => p (a (e i))))
    (ind₁ : LinearIndependent k (fun i g => p (b (u i) g))) :
    SplitTerms (Positive.short a b δ lc chain closed) := by
  refine ⟨(split_of_independent res nil p ps e a ind₀).range,
    split_range_inclusion b lc (split_one res nil p ps u b lc ind₁),?_⟩
  unfold Positive.short
  exact Split.of_subsingleton _

end Selmer.PositiveQuotient

#print axioms Selmer.PositiveQuotient.Split.descend
#print axioms Selmer.PositiveQuotient.Descent.isQuotient
#print axioms Selmer.PositiveQuotient.Terms.split
#print axioms Selmer.PositiveQuotient.SplitTerms.silent
#print axioms Selmer.PositiveQuotient.SplitTerms.ordinary
#print axioms Selmer.PositiveQuotient.SplitTerms.short
