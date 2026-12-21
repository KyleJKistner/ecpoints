import Selmer.AutomaticSplit

/-!
# Extending one positive complex from constant cochains

At a silent place all the positive terms are zero, so the action
on the coefficients can change. At every other place use the fixed
local action. Each new term is the span of the original cochains.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ConstantPositive
open Primitive ContinuousFibre Bar

variable {R B V W G : Type*} [CommRing R] [CommRing B]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module B W]
  [Group G] {N : G → Filter G} {L : G →* Module.End R V}
  {H : G →* Module.End B W}

def extend (B : Type*) [CommRing B] [Module B W] (i : V →+ W) (U : Submodule R V) :
    Submodule B W := Submodule.span B (Set.range (fun x : U => i x.val))

theorem image {φ : B →+* R} (onto : Function.Surjective φ)
    (i : V →+ W) (q : W →+ V) (smul : ∀ b x, q (b • x) = φ b • q x)
    (back : ∀ x, q (i x) = x) (U : Submodule R V) (y : V) :
    y ∈ U ↔ ∃ x ∈ extend B i U, q x = y := by
  refine PositiveQuotient.image_of_span onto q smul (fun x : U => i x.val) rfl ?_ y
  simp only [back]
  rw [show Set.range (fun x : U => x.val) = (U : Set V) from Subtype.range_coe,Submodule.span_eq]

private def third (H : G →* Module.End B W) :
    (G → G → W) →ₗ[B] (G → G → G → W) where
  toFun := d2 H
  map_add' a b := by
    funext g h l
    simp only [d2,Pi.add_apply,map_add]
    abel
  map_smul' t a := by
    funext g h l
    simp only [d2,Pi.smul_apply,map_smul,smul_add,smul_sub,RingHom.id_apply]

variable (i : V →+ W) (P : Positive L N)
  (compat : (∀ g x, i (L g x) = H g (i x)) ∨ P = Positive.silent L N)

def positive : Positive H N where
  u0 := extend B i P.u0
  u1 := extend B (i.compLeft G) P.u1
  u2 := extend B ((i.compLeft G).compLeft G) P.u2
  u3 := extend B (((i.compLeft G).compLeft G).compLeft G) P.u3
  lc1 := by
    have h : extend B (i.compLeft G) P.u1 ≤ c1 B W N := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩ g
      exact (P.lc1 x.val x.property g).mono fun _ e => congrArg i e
    exact fun _ hx => h hx
  lc2 := by
    have h : extend B ((i.compLeft G).compLeft G) P.u2 ≤ c2 B W N := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩ g h
      obtain ⟨U,hU,T,hT,e⟩ := P.lc2 x.val x.property g h
      exact ⟨U,hU,T,hT,fun a ha b hb => congrArg i (e a ha b hb)⟩
    exact fun _ hx => h hx
  lc3 := by
    have h : extend B (((i.compLeft G).compLeft G).compLeft G) P.u3 ≤ c3 B W N := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩ g h l
      obtain ⟨U,hU,T,hT,A,hA,e⟩ := P.lc3 x.val x.property g h l
      exact ⟨U,hU,T,hT,A,hA,fun a ha b hb c hc => congrArg i (e a ha b hb c hc)⟩
    exact fun _ hx => h hx
  low := by
    have h : extend B i P.u0 ≤
        (extend B (i.compLeft G) P.u1).comap (FibreSubgroup.principal H) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      apply Submodule.subset_span
      refine ⟨⟨d0 L x.val,P.low x.val x.property⟩,?_⟩
      funext g
      change i (L g x.val - x.val) = H g (i x.val) - i x.val
      rcases compat with e|e
      · rw [map_sub,e]
      · have z : x.val = 0 := (Submodule.mem_bot R).mp (by
          simpa only [e,Positive.silent] using x.property)
        simp [z]
    exact fun _ hx => h hx
  mid := by
    have h : extend B (i.compLeft G) P.u1 ≤
        (extend B ((i.compLeft G).compLeft G) P.u2).comap (FibreSubgroup.coboundary H) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      apply Submodule.subset_span
      refine ⟨⟨d1 L x.val,P.mid x.val x.property⟩,?_⟩
      funext g h
      change i (L g (x.val h) - x.val (g*h) + x.val g) =
        H g (i (x.val h)) - i (x.val (g*h)) + i (x.val g)
      rcases compat with e|e
      · rw [map_add,map_sub,e]
      · have z : x.val = 0 := (Submodule.mem_bot R).mp (by
          simpa only [e,Positive.silent] using x.property)
        simp [z]
    exact fun _ hx => h hx
  high := by
    have h : extend B ((i.compLeft G).compLeft G) P.u2 ≤
        (extend B (((i.compLeft G).compLeft G).compLeft G) P.u3).comap (third H) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      apply Submodule.subset_span
      refine ⟨⟨d2 L x.val,P.high x.val x.property⟩,?_⟩
      funext g h l
      change i (L g (x.val h l) - x.val (g*h) l + x.val g (h*l) - x.val g h) =
        H g (i (x.val h l)) - i (x.val (g*h) l) + i (x.val g (h*l)) - i (x.val g h)
      rcases compat with e|e
      · rw [map_sub,map_add,map_sub,e]
      · have z : x.val = 0 := (Submodule.mem_bot R).mp (by
          simpa only [e,Positive.silent] using x.property)
        simp [z]
    exact fun _ hx => h hx
end Selmer.ConstantPositive
#print axioms Selmer.ConstantPositive.image
#print axioms Selmer.ConstantPositive.positive
