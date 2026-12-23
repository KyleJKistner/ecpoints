import MRField.Release.Selmer.ScalarRealization

/-!
# Continuous scalar H², reciprocity and the compact trace

Use the quotient of continuous scalar two-cocycles by continuous
one-coboundaries. Localization in this quotient is injective precisely
when the cochain condition used in Primitive holds. We record the
implication from the kernel pairing of Poitou–Tate and vanishing
of locally trivial continuous additive characters.

For sites with two marked primes we construct scalar trace data from
local H² functionals and reciprocity on global H². This removes all
choices of cochain representatives and extensions from the input.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ScalarRealization
open Boundary Primitive Filter TraceExtension

variable {Γ S k : Type*} [Group Γ] [Field k]

/-- Continuity of group multiplication and of the scalar action. -/
structure Conditions (χ : Γ →* k) (N : Γ → Filter Γ) : Prop where
  mul : ∀ g h, ∀ U ∈ N (g*h), ∃ P ∈ N g, ∃ Q ∈ N h, ∀ x ∈ P, ∀ y ∈ Q, x*y ∈ U
  lc : LC₁ N χ

variable {χ : Γ →* k} {N : Γ → Filter Γ}

namespace Conditions
variable (H : Conditions χ N)

include H in
theorem cob_mem (b : Γ → k) (hb : LC₁ N b) : d₁ χ b ∈ cycles χ N := by
  rw [mem_cycles]
  constructor
  · intro g h
    obtain ⟨P,hP,Q,hQ,e⟩ := H.mul g h _ (hb (g*h))
    refine ⟨P ∩ {x | χ x = χ g ∧ b x = b g}, inter_mem hP ((H.lc g).and (hb g)),
      Q ∩ {y | b y = b h}, inter_mem hQ (hb h), ?_⟩
    intro x hx y hy
    have ex : χ x = χ g ∧ b x = b g := hx.2
    have ey : b y = b h := hy.2
    have exy : b (x*y) = b (g*h) := e x hx.1 y hy.1
    rw [d₁,d₁,ex.1,ex.2,ey,exy]
  · funext g h i
    simp only [d₂,d₁,map_mul,mul_assoc,Pi.zero_apply,mul_add,mul_sub]
    abel

def cob : localSpace N k →ₗ[k] cycles χ N where
  toFun b := ⟨d₁ χ b.val,H.cob_mem _ b.property⟩
  map_add' a b := by
    apply Subtype.ext
    funext g h
    change d₁ χ (a.val + b.val) g h = d₁ χ a.val g h + d₁ χ b.val g h
    simp only [d₁,Pi.add_apply,mul_add]
    abel
  map_smul' r b := by
    apply Subtype.ext
    funext g h
    change d₁ χ (r • b.val) g h = r * d₁ χ b.val g h
    simp only [d₁,Pi.smul_apply,smul_eq_mul,mul_add,mul_sub]
    rw [mul_left_comm]

/-- Continuous scalar H² in inhomogeneous cochains. -/
abbrev H2 := cycles χ N ⧸ LinearMap.range H.cob

def cls : cycles χ N →ₗ[k] H.H2 := (LinearMap.range H.cob).mkQ

theorem cls_zero (z : cycles χ N) :
    H.cls z = 0 ↔ ∃ b : Γ → k, LC₁ N b ∧ d₁ χ b = z.val := by
  rw [cls,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b.val,b.property,congrArg Subtype.val hb⟩
  · rintro ⟨b,hb,e⟩
    exact ⟨⟨b,hb⟩,Subtype.ext e⟩

theorem cls_surjective : Function.Surjective H.cls :=
  (LinearMap.range H.cob).mkQ_surjective

end Conditions

section Pullback
variable {D : Type*} [Group D] {O : D → Filter D}
    (π : D →* Γ) (H : Conditions χ N) (L : Conditions (χ.comp π) O)
    (hπ : ∀ g, Tendsto π (O g) (N (π g)))

def pull (χ : Γ →* k) : cycles χ N →ₗ[k] cycles (χ.comp π) O where
  toFun z := ⟨fun g h => z.val (π g) (π h),by
    obtain ⟨hz,hc⟩ := mem_cycles.mp z.property
    rw [mem_cycles]
    constructor
    · intro g h
      obtain ⟨P,hP,Q,hQ,e⟩ := hz (π g) (π h)
      exact ⟨π ⁻¹' P,(hπ g) hP,π ⁻¹' Q,(hπ h) hQ,
        fun x hx y hy => e (π x) hx (π y) hy⟩
    · funext g h i
      simpa only [d₂,MonoidHom.comp_apply,map_mul,Pi.zero_apply] using
        congrFun (congrFun (congrFun hc (π g)) (π h)) (π i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pullback of classes along a continuous group homomorphism. -/
def res : H.H2 →ₗ[k] L.H2 :=
  (LinearMap.range H.cob).liftQ (L.cls.comp (pull π hπ χ)) (by
    rintro _ ⟨b,rfl⟩
    rw [LinearMap.mem_ker,LinearMap.comp_apply,L.cls_zero]
    refine ⟨fun g => b.val (π g), fun g => (hπ g).eventually (b.property (π g)), ?_⟩
    funext g h
    change d₁ (χ.comp π) _ g h = d₁ χ b.val (π g) (π h)
    simp only [d₁,MonoidHom.comp_apply,map_mul])

theorem res_cls (z : cycles χ N) :
    res π H L hπ (H.cls z) = L.cls (pull π hπ χ z) := rfl

end Pullback

section Localization
variable (P : Places S Γ N) (H : Conditions χ N)
    (L : ∀ v, Conditions (χ.comp (P.loc v)) (P.M v))

def localization : H.H2 →ₗ[k] ∀ v, (L v).H2 :=
  LinearMap.pi fun v => res (P.loc v) H (L v) (P.cont v)

theorem loc_cls (z : cycles χ N) (v : S) :
    localization P H L (H.cls z) v = (L v).cls (pull (P.loc v) (P.cont v) χ z) := rfl

theorem injective_iff :
    Function.Injective (localization P H L) ↔ InjectiveH₂ P χ := by
  constructor
  · intro inj a ha hc trivial
    let z : cycles χ N := ⟨a,mem_cycles.mpr ⟨ha,hc⟩⟩
    apply (H.cls_zero z).mp
    apply inj
    rw [map_zero]
    funext v
    rw [loc_cls,Pi.zero_apply,(L v).cls_zero]
    exact trivial v
  · intro inj x y hx
    apply sub_eq_zero.mp
    have e : localization P H L (x - y) = 0 := by rw [map_sub, hx]; exact sub_self (localization P H L y)
    obtain ⟨z,hz⟩ := H.cls_surjective (x-y)
    rw [← hz] at e ⊢
    obtain ⟨ha,hc⟩ := mem_cycles.mp z.property
    rw [H.cls_zero]
    apply inj _ ha hc
    intro v
    have h := congrFun e v
    rw [loc_cls,Pi.zero_apply,(L v).cls_zero] at h
    exact h

/-- The locally trivial H¹ for the trivial scalar action. In degree one
with this action there are no nonzero coboundaries. -/
def characters (k : Type*) [Field k] (P : Places S Γ N) :
    Submodule k (Γ → k) where
  carrier := {f | LC₁ N f ∧ (∀ g h, f (g*h) = f g + f h) ∧ (∀ v g, f (P.loc v g) = 0)}
  zero_mem' := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun _ _ => (zero_add _).symm,fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,af,zf⟩ ⟨hg,ag,zg⟩
    refine ⟨fun x => ((hf x).and (hg x)).mono fun _ e =>
      congrArg₂ (· + ·) e.1 e.2, ?_, ?_⟩
    · intro x y
      simp only [Pi.add_apply,af,ag]
      abel
    · intro v x
      simp only [Pi.add_apply,zf,zg,add_zero]
  smul_mem' := by
    rintro c f ⟨hf,af,zf⟩
    exact ⟨fun x => (hf x).mono fun _ e => congrArg (c • ·) e,
      fun x y => by simp only [Pi.smul_apply,af,smul_add],
      fun v x => by simp only [Pi.smul_apply,zf,smul_zero]⟩

/-- Only left nondegeneracy of the Poitou–Tate pairing on the two
local-global kernels is required. In the arithmetic application k is
the prime field and χ is the mod-p cyclotomic character. -/
theorem injective_of_pairing
    (pt : LinearMap.ker (localization P H L) →ₗ[k] (characters k P →ₗ[k] k))
    (nondeg : Function.Injective pt)
    (h : ∀ f : Γ → k, LC₁ N f → (∀ g h, f (g*h) = f g + f h) →
      (∀ v g, f (P.loc v g) = 0) → f = 0) :
    InjectiveH₂ P χ := by
  apply (injective_iff P H L).mp
  intro x y e
  let z : LinearMap.ker (localization P H L) :=
    ⟨x - y,LinearMap.mem_ker.mpr (by rw [map_sub, e]; exact sub_self (localization P H L y))⟩
  have hz : z = 0 := by
    apply nondeg
    apply LinearMap.ext
    intro a
    have ha : a = 0 := Subtype.ext (h a.val a.property.1 a.property.2.1 a.property.2.2)
    rw [ha,map_zero,map_zero]
  exact sub_eq_zero.mp (congrArg Subtype.val hz)

end Localization

namespace Conditions
variable (H : Conditions χ N) (I : H.H2 →ₗ[k] k)

/-- Choose a linear extension to all raw two-cochains. The values of
this extension on cocycles are independent of the choice. -/
def extend : (Γ → Γ → k) →ₗ[k] k :=
  (I.comp H.cls).exists_extend.choose

theorem extend_cls (z : cycles χ N) : H.extend I z.val = I (H.cls z) :=
  LinearMap.congr_fun (I.comp H.cls).exists_extend.choose_spec z

theorem extend_cob (b : Γ → k) (hb : LC₁ N b) : H.extend I (Bar.s1 χ b) = 0 := by
  let z : cycles χ N := ⟨d₁ χ b,H.cob_mem b hb⟩
  change H.extend I z.val = _
  rw [H.extend_cls, (H.cls_zero z).mpr ⟨b,hb,rfl⟩, map_zero]

end Conditions

namespace Data
variable (A : Sites Γ S) [Fintype S] {O : ∀ v, A.D v → Filter (A.D v)}
    (H : Conditions χ N) (L : ∀ v, Conditions (χ.comp (A.loc v)) (O v))
    (cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g)))
    (I : ∀ v, (L v).H2 →ₗ[k] k)
    (recip : ∀ a : H.H2, ∑ v, I v (res (A.loc v) H (L v) (cont v) a) = 0)

/-- Input consists of local invariants on scalar H² and global
reciprocity on scalar H², both over k. -/
def ofLocal : Data A χ N O where
  inv v := (L v).extend (I v)
  boundary v := (L v).extend_cob (I v)
  reciprocity a ha hc := by
    let z : cycles χ N := ⟨a,mem_cycles.mpr ⟨ha,hc⟩⟩
    refine Eq.trans (Finset.sum_congr rfl ?_) (recip (H.cls z))
    intro v _
    rw [res_cls]
    exact (L v).extend_cls (I v) (pull (A.loc v) (cont v) χ z)

/-- Read the invariant of a local continuous two-cycle in cohomology. -/
theorem ofLocal_inv (v : S) (z : cycles (χ.comp (A.loc v)) (O v)) :
    (ofLocal A H L cont I recip).inv v z.val = I v ((L v).cls z) :=
  (L v).extend_cls (I v) z

variable (R : Type*) [CommRing R] [Algebra k R] [FiniteDimensional k R] [DecidableEq S]

theorem ofLocal_value (v : S) (z : cycles (χ.comp (A.loc v)) (O v)) :
    (ofLocal A H L cont I recip).trace R
      (A.atPlace v (fun g h => algebraMap k R (z.val g h))) =
    algebraMap k R (I v ((L v).cls z)) := by
  rw [value,ofLocal_inv]

theorem ofLocal_reduced_multiple {G : Type*} [Group G] {B : Sites G S}
    (s : CochainLift.Square A B) (v : S) (b : B.D v → B.D v → k) (a : R)
    (hz : (fun g h => b (s.r v g) (s.r v h)) ∈ cycles (χ.comp (A.loc v)) (O v)) :
    s.reduced ((ofLocal A H L cont I recip).dual R)
      (B.atPlace v (fun g h => a * algebraMap k R (b g h))) =
      a * algebraMap k R (I v ((L v).cls ⟨_,hz⟩)) := by
  rw [reduced_multiple,← ofLocal_inv A H L cont I recip]

end Data

#print axioms injective_iff
#print axioms injective_of_pairing
#print axioms Data.ofLocal
#print axioms Data.ofLocal_value
#print axioms Data.ofLocal_reduced_multiple

end Selmer.ScalarRealization
