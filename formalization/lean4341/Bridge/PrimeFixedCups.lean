import Bridge.PrimeFixedProjective

/-!
# Local cup primitives for a constant positive image

Extend the residual scalar primitive on each pair of generators.
The right variable is conjugate linear. The span argument does
not assume finite dimensionality of the positive image.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 4200

namespace ECPoints.Global.Prime.Excision.Constants
open Selmer Boundary ContinuousFibre Primitive ResidualRows
open Module Function PositiveQuotient ConstantPositive
open scoped Classical
variable {k R W V : Type*} [Field k] [CommRing R]
  [AddCommGroup W] [Module k W] [AddCommGroup V] [Module R V]
  {G : Type*} [Group G]
open Selmer.Bar

private def cob (N : G → Filter G) (χ : G →* R) : Submodule R (G → G → R) where
  carrier := {a | ∃ b, LC₁ N b ∧ s1 χ b = a}
  zero_mem' := ⟨0,(c1 R R N).zero_mem,by funext g h; simp [s1]⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨a + b,(c1 R R N).add_mem ha hb,?_⟩
    funext g h
    simp only [s1,Pi.add_apply,mul_add]
    abel
  smul_mem' := by
    rintro r _ ⟨a,ha,rfl⟩
    refine ⟨r • a,(c1 R R N).smul_mem _ ha,?_⟩
    funext g h
    simp only [s1,Pi.smul_apply,smul_eq_mul,mul_add,mul_sub]
    rw [mul_left_comm]

variable {N : G → Filter G} [StarRing R] {χ : G →* R}
  {f : Translation.Form R V} {L : G →* Module.End R V}

private theorem cup_span {S : Set (G → V)}
    (h : ∀ x ∈ S, ∀ y ∈ S, cup11 f L x y ∈ cob N χ)
    (x : G → V) (hx : x ∈ Submodule.span R S)
    (y : G → V) (hy : y ∈ Submodule.span R S) : cup11 f L x y ∈ cob N χ := by
  induction hx using Submodule.span_induction with
  | zero =>
    have eq : cup11 f L 0 y = 0 := by funext g h; simp [cup11]
    exact eq.symm ▸ (cob N χ).zero_mem
  | add x z _ _ h₁ h₂ =>
    have eq : cup11 f L (x + z) y = cup11 f L x y + cup11 f L z y :=
      funext fun _ => funext fun _ => f.add _ _ _
    exact eq.symm ▸ (cob N χ).add_mem h₁ h₂
  | smul r x _ hx =>
    have eq : cup11 f L (r • x) y = r • cup11 f L x y :=
      funext fun _ => funext fun _ => f.smul _ _ _
    exact eq.symm ▸ (cob N χ).smul_mem r hx
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero =>
      have eq : cup11 f L x 0 = 0 := by funext g h; simp [cup11]
      exact eq.symm ▸ (cob N χ).zero_mem
    | add y z _ _ h₁ h₂ =>
      have eq : cup11 f L x (y + z) = cup11 f L x y + cup11 f L x z := by
        funext g h
        simp only [cup11,Pi.add_apply,map_add,Bar.add_right]
      exact eq.symm ▸ (cob N χ).add_mem h₁ h₂
    | smul r y _ hy =>
      have eq : cup11 f L x (r • y) = star r • cup11 f L x y := by
        funext g h
        simp only [cup11,Pi.smul_apply,map_smul,f.smul_right,smul_eq_mul]
      exact eq.symm ▸ (cob N χ).smul_mem _ hy

private theorem positive_pair {P : Positive L N} (good : P.Good f χ)
    (x : G → V) (hx : x ∈ P.u1) (y : G → V) (hy : y ∈ P.u1) :
    ∃ b, LC₁ N b ∧ s1 χ b = cup11 f L x y := by
  rcases good with ⟨U,stable,isotr,_,one,_⟩ | ⟨_,exact⟩
  · refine ⟨0,(c1 R R N).zero_mem,?_⟩
    funext g h
    exact (show s1 χ 0 g h = 0 by simp [s1]).trans
      (isotr _ (one x hx g) _ (stable g _ (one y hy h))).symm
  · exact exact _ hx _ hy

variable [StarRing k] {f₀ : Translation.Form k W} {χ₀ : G →* k}
  {L₀ : G →* Module.End k W}
  (ι : k →+* R) (i : W →+ V)
  (Q : Positive L₀ N)
  (compat : (∀ g x, i (L₀ g x) = L g (i x)) ∨ Q = Positive.silent _ _)
  (pair : ∀ x y, ι (f₀.pair x y) = f.pair (i x) (i y))
  (scal : ∀ g, ι (χ₀ g) = χ g)

include pair scal in
theorem good (good₀ : Q.Good f₀ χ₀) (trunc : Q.u2 = ⊥) :
    (ConstantPositive.positive i Q compat).Good f χ := by
  right
  constructor
  · change ConstantPositive.extend R _ Q.u2 = ⊥
    rw [trunc,extend_bot]
  · apply cup_span
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rcases compat with act | silent
    · obtain ⟨b,hb,db⟩ := positive_pair good₀ _ x.property _ y.property
      refine ⟨ι ∘ b,fun g => (hb g).mono fun _ h => congrArg ι h,?_⟩
      funext g h
      have eq := congrArg ι (congrFun (congrFun db g) h)
      change s1 χ (ι ∘ b) g h = cup11 f L (i ∘ x.val) (i ∘ y.val) g h
      simpa only [s1,cup11,comp_apply,map_sub,map_add,map_mul,scal,pair,act] using eq
    · have ex : x.val = 0 := (Submodule.mem_bot k).mp (by
        simpa only [silent,Positive.silent] using x.property)
      have eq : cup11 f L (i ∘ x.val) (i ∘ y.val) = 0 := by
        funext g h
        simp [cup11,ex]
      exact eq.symm ▸ (cob N χ).zero_mem

end ECPoints.Global.Prime.Excision.Constants

#print axioms ECPoints.Global.Prime.Excision.Constants.good
