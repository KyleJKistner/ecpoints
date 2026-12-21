import Selmer.ArithInvOne

/-!
# Ordinary integral H² and the product formula

Two constructions are provided. Given ordinary invariant maps on H²
and the product formula, one obtains the mixed trace data immediately.
A normalized functional on compact tables also produces these ordinary
invariant maps. The second route will be used with Bockstein lifting.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Primitive Boundary Filter ContinuousFibre RawFibre Bar Subcomplex MixedTrace

variable {Γ S R : Type*} [CommRing R] [Group Γ] (ω : Γ →* R) (N : Γ → Filter Γ)

def boundaries : Submodule R (cycles ω N) :=
  (LinearMap.range (FibreSubgroup.coboundary (scalar ω) ∘ₗ (c1 R R N).subtype)).comap
    (cycles ω N).subtype

abbrev H2 := (cycles ω N) ⧸ boundaries ω N

def cls : cycles ω N →ₗ[R] H2 ω N := (boundaries ω N).mkQ

variable {ω N}

theorem cls_zero (z : cycles ω N) :
    cls ω N z = 0 ↔ ∃ b, LC₁ N b ∧ s1 ω b = z.val := by
  rw [cls,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨b,hb⟩ => ⟨b.val,b.property,hb⟩,fun ⟨b,hb,h⟩ => ⟨⟨b,hb⟩,h⟩⟩

theorem cls_surjective (ω : Γ →* R) (N : Γ → Filter Γ) :
    Function.Surjective (cls ω N) := (boundaries ω N).mkQ_surjective

variable {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
  (cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g)))

def pull (ω : Γ →* R) (v : S) :
    cycles ω N →ₗ[R] cycles (ω.comp (A.loc v)) (O v) where
  toFun z := ⟨A.restrict₂ z.val v,restrict_mem (A.loc v) (cont v) z⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restriction (ω : Γ →* R) (v : S) :
    H2 ω N →ₗ[R] H2 (ω.comp (A.loc v)) (O v) :=
  (boundaries ω N).liftQ (cls _ _ ∘ₗ pull cont ω v) (by
    intro z hz
    obtain ⟨b,hb,e⟩ := (cls_zero z).mp ((Submodule.Quotient.mk_eq_zero _).mpr hz)
    apply (cls_zero _).mpr
    refine ⟨b ∘ A.loc v,fun g => (cont v g).eventually (hb _),?_⟩
    change _ = A.restrict₂ z.val v
    rw [← e]
    funext g h
    simp [s1,Sites.restrict₂])

theorem restriction_cls (z : cycles ω N) (v : S) :
    restriction cont ω v (cls ω N z) = cls (ω.comp (A.loc v)) (O v) (pull cont ω v z) := rfl

section Ordinary
variable [Fintype S] (mul : ∀ v, MulCont (O v))
    (lc : ∀ v, LC₁ (O v) (ω.comp (A.loc v)))
    (I : ∀ v, H2 (ω.comp (A.loc v)) (O v) →ₗ[R] R)
    (recip : ∀ x : H2 ω N, ∑ v, I v (restriction cont ω v x) = 0)

/-- The ordinary scalar input over any commutative coefficient ring. -/
def ofH2 : MixedTrace.Data A ω N O where
  mul := mul
  lc := lc
  cont := cont
  inv v := I v ∘ₗ cls _ _
  boundary v b hb := by
    rw [LinearMap.comp_apply,(cls_zero _).mpr ⟨b,hb,rfl⟩,map_zero]
  reciprocity a := recip (cls ω N a)

/-- A single surjective local invariant supplies a normalized cycle. -/
theorem ofH2_witness (v : S) (surj : Function.Surjective (I v)) :
    ∃ z, (ofH2 cont mul lc I recip).inv v z = 1 := by
  obtain ⟨x,hx⟩ := surj 1
  obtain ⟨z,rfl⟩ := cls_surjective _ _ x
  exact ⟨z,hx⟩

end Ordinary

variable [DecidableEq S] {tr : A.Top R →ₗ[R] R} (kill : Descends A ω tr N O)

include kill in
theorem local_zero (v : S) (b : A.D v → R) (hb : LC₁ (O v) b) :
    tr (A.atPlace v (s1 (ω.comp (A.loc v)) b)) = 0 := by
  let u : ∀ w, A.D w → R := Pi.single v b
  have lc (w : S) : LC₁ (O w) (u w) := by
    by_cases e : w = v
    · subst w
      simpa [u] using hb
    · rw [show u w = 0 from Pi.single_eq_of_ne e _]
      exact (c1 R R (O w)).zero_mem
  have e : cob A ω 0 u = -A.atPlace v (s1 (ω.comp (A.loc v)) b) := by
    apply Prod.ext
    · funext g i j
      simp [cob,s2,d₂,Sites.atPlace]
    · funext w g i
      by_cases hw : w = v
      · subst w
        simp [cob,Sites.restrict₂,Sites.atPlace,u]
      · simp [cob,Sites.restrict₂,Sites.atPlace,u,hw,s1]
  have f := kill 0 u (c2 R R N).zero_mem lc
  rw [e,map_neg,neg_eq_zero] at f
  exact f

def atSite (v : S) :
    cycles (ω.comp (A.loc v)) (O v) →ₗ[R] A.Top R where
  toFun z := A.atPlace v z.val
  map_add' x y := by
    apply Prod.ext
    · simp [Sites.atPlace]
    · funext w
      by_cases e : w = v
      · subst w; simp [Sites.atPlace]
      · simp [Sites.atPlace,e]
  map_smul' r x := A.atPlace_smul v r x.val

def invariant (v : S) : H2 (ω.comp (A.loc v)) (O v) →ₗ[R] R :=
  (boundaries (ω.comp (A.loc v)) (O v)).liftQ (tr ∘ₗ atSite (ω := ω) (O := O) (A := A) v) (by
    intro z hz
    obtain ⟨b,hb,e⟩ := (cls_zero z).mp ((Submodule.Quotient.mk_eq_zero _).mpr hz)
    change tr (A.atPlace v z.val) = 0
    rw [← e]
    exact local_zero kill v _ hb)

theorem invariant_cls (v : S) (z : cycles (ω.comp (A.loc v)) (O v)) :
    invariant kill v (cls (ω.comp (A.loc v)) (O v) z) = tr (A.atPlace v z.val) := rfl

variable [Fintype S]

theorem product_formula (x : H2 ω N) :
    ∑ v, invariant kill v (restriction cont ω v x) = 0 := by
  obtain ⟨z,rfl⟩ := cls_surjective _ _ x
  have e : cob A ω z.val 0 = (0,A.restrict₂ z.val) := by
    refine Prod.ext (show d₂ ω z.val = 0 from z.property.2) ?_
    funext v g h
    simp [cob,s1]
  have h := kill z.val 0 z.property.1 (fun v => (c1 R R (O v)).zero_mem)
  rw [e,A.decompose,map_sum] at h
  exact h

def fromTrace (mul : ∀ v, MulCont (O v)) (lc : ∀ v, LC₁ (O v) (ω.comp (A.loc v))) :
    MixedTrace.Data A ω N O :=
  ofH2 cont mul lc (invariant kill) (product_formula cont kill)

end Selmer.ArithInv

#print axioms Selmer.ArithInv.ofH2
#print axioms Selmer.ArithInv.ofH2_witness
#print axioms Selmer.ArithInv.product_formula
#print axioms Selmer.ArithInv.fromTrace
