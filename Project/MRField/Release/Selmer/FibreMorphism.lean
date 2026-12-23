import MRField.Release.Selmer.FibreQuotient

/-!
# General coefficient maps on continuous fibre cochains

An equivariant semilinear coefficient map taking the positive terms into
the corresponding positive terms in degrees one and two induces maps of
the actual fibre terms. Commutation with the middle differential and
preservation of closed degree-two cochains hold for any scalar map.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer
open Boundary ContinuousFibre Subcomplex Bar

variable {B S V W Γ ι : Type*} [CommRing B] [CommRing S]
  [AddCommGroup V] [Module B V] [AddCommGroup W] [Module S W]
  [Group Γ] {L : Γ →* Module.End B V} {L' : Γ →* Module.End S W}
  {N : Γ → Filter Γ} {A : Sites Γ ι} {O : ∀ v, A.D v → Filter (A.D v)}

namespace FibreMorphism

/-- The coefficient compatibility needed in degrees one and two. -/
structure Data (F : Diagram A L N O) (G : Diagram A L' N O)
    (φ : B →+* S) (p : V →+ W) : Prop where
  smul : ∀ r x, p (r • x) = φ r • p x
  act : ∀ g x, p (L g x) = L' g (p x)
  reduce₁ : ∀ v x, x ∈ (F.pos v).u1 → (fun g => p (x g)) ∈ (G.pos v).u1
  reduce₂ : ∀ v z, z ∈ (F.pos v).u2 → (fun g h => p (z g h)) ∈ (G.pos v).u2

end FibreMorphism

variable {φ : B →+* S} {p : V →+ W} {F : Diagram A L N O} {G : Diagram A L' N O}

namespace FibreMorphism.Data
variable (D : Data F G φ p)

def one : F.X →+ G.X where
  toFun x := ⟨(fun g => p (x.val.1 g), fun v g => p (x.val.2.1 v g),
    fun v => p (x.val.2.2 v)), by
      obtain ⟨hx,hu⟩ := (F.mem_X _).mp x.property
      exact (G.mem_X _).mpr ⟨fun g => (hx g).mono fun _ e => congrArg p e,
        fun v => D.reduce₁ v _ (hu v)⟩⟩
  map_zero' := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext g; exact map_zero p
    · funext v g; exact map_zero p
    · funext v; exact map_zero p
  map_add' _ _ := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext g; exact map_add p _ _
    · funext v g; exact map_add p _ _
    · funext v; exact map_add p _ _

def two : F.Y →+ G.Y where
  toFun z := ⟨(fun g h => p (z.val.1 g h), fun v g h => p (z.val.2.1 v g h),
    fun v g => p (z.val.2.2 v g)), by
      obtain ⟨hz,hu,hc⟩ := (F.mem_Y _).mp z.property
      refine (G.mem_Y _).mpr ⟨?_,fun v => D.reduce₂ v _ (hu v),?_⟩
      · intro g h
        obtain ⟨U,hU,T,hT,e⟩ := hz g h
        exact ⟨U,hU,T,hT,fun a ha b hb => congrArg p (e a ha b hb)⟩
      · exact fun v g => (hc v g).mono fun _ e => congrArg p e⟩
  map_zero' := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext g h; exact map_zero p
    · funext v g h; exact map_zero p
    · funext v g; exact map_zero p
  map_add' _ _ := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext g h; exact map_add p _ _
    · funext v g h; exact map_add p _ _
    · funext v g; exact map_add p _ _

theorem one_smul (r : B) (x : F.X) : D.one (r • x) = φ r • D.one x := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext g; exact D.smul r _
  · funext v g; exact D.smul r _
  · funext v; exact D.smul r _

theorem two_smul (r : B) (z : F.Y) : D.two (r • z) = φ r • D.two z := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext g h; exact D.smul r _
  · funext v g h; exact D.smul r _
  · funext v g; exact D.smul r _

theorem comm₁ (x : F.X) : D.two (F.differential₁ x) = G.differential₁ (D.one x) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext g h
    change p (d1 L x.val.1 g h) = d1 L' (fun i => p (x.val.1 i)) g h
    simp only [d1,map_add,map_sub,D.act]
  · funext v g h
    change p (d1 (L.comp (A.loc v)) (x.val.2.1 v) g h) =
      d1 (L'.comp (A.loc v)) (fun i => p (x.val.2.1 v i)) g h
    simp only [d1,MonoidHom.comp_apply,map_add,map_sub,D.act]
  · funext v g
    change p (x.val.1 (A.loc v g) - x.val.2.1 v g - d0 (L.comp (A.loc v)) (x.val.2.2 v) g) =
      p (x.val.1 (A.loc v g)) - p (x.val.2.1 v g) - d0 (L'.comp (A.loc v)) (p (x.val.2.2 v)) g
    simp only [d0,MonoidHom.comp_apply,map_sub,D.act]

/-- The degree-three equation can be checked on raw cochains. -/
theorem closed (y : F.Y) (hy : upper A L y.val = 0) :
    upper A L' (D.two y).val = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext a b c
    have h := congrArg p (congrArg (fun t : Three A V => t.1 a b c) hy)
    simpa only [upper,d2,two,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      Prod.fst_zero,Pi.zero_apply,map_zero,map_add,map_sub,D.act] using h
  · funext v a b c
    have h := congrArg p (congrArg (fun t : Three A V => t.2.1 v a b c) hy)
    simpa only [upper,d2,two,AddMonoidHom.coe_mk,ZeroHom.coe_mk,MonoidHom.comp_apply,
      Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,map_zero,map_add,map_sub,D.act] using h
  · funext v a b
    have h := congrArg p (congrArg (fun t : Three A V => t.2.2 v a b) hy)
    simpa only [upper,d1,two,AddMonoidHom.coe_mk,ZeroHom.coe_mk,MonoidHom.comp_apply,
      Prod.snd_zero,Pi.zero_apply,Pi.sub_apply,map_zero,map_add,map_sub,D.act] using h

end FibreMorphism.Data

namespace FibreQuotient.Data
variable (D : Data F G φ p)

/-- Keep the covariance properties of a coefficient quotient. -/
def toMorphism : FibreMorphism.Data F G φ p where
  smul := D.smul
  act := D.act
  reduce₁ v := (D.pos v).reduce₁
  reduce₂ v := (D.pos v).reduce₂

@[simp] theorem toMorphism_one : D.toMorphism.one = D.one := rfl

@[simp] theorem toMorphism_two : D.toMorphism.two = D.two := rfl

end FibreQuotient.Data
end Selmer

#print axioms Selmer.FibreMorphism.Data.one_smul
#print axioms Selmer.FibreMorphism.Data.two_smul
#print axioms Selmer.FibreMorphism.Data.comm₁
#print axioms Selmer.FibreMorphism.Data.closed
#print axioms Selmer.FibreQuotient.Data.toMorphism
#print axioms Selmer.FibreQuotient.Data.toMorphism_one
#print axioms Selmer.FibreQuotient.Data.toMorphism_two
