import MRField.Release.Selmer.KummerControlIntegral
import MRField.Release.Selmer.Active
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-!
# Continuous integral scalar H² and detection by arbitrary finite levels

A finite primitive need not lift compatibly through the tower. Lift one
at a time, divide its defect as a continuous two-cocycle, and use the
integral local invariant to test infinite divisibility. This works for
the multiple of the class supplied by corestriction, even when the
index of the splitting group is divisible by the residual prime.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilLocal
open Filter Primitive Bar ContinuousFibre KummerControl

variable {R G : Type*} [CommRing R] [Group G]
  {N : G → Filter G} {π : R} {χ : G →* R}

/-- The zero kernel test for an integral scalar invariant can use any
domain with well-founded strict divisibility, in particular a DVR. -/
theorem separated [IsDomain R] [WfDvdMonoid R] (hπ : ¬IsUnit π) {x : R}
    (h : ∀ m : ℕ, π ^ m ∣ x) : x = 0 := by
  by_contra hx
  obtain ⟨a, ⟨n,ha⟩,min⟩ := wellFounded_dvdNotUnit.has_min
    {u : R | ∃ n : ℕ, π ^ n * u = x} ⟨x,0,by simp⟩
  obtain ⟨b,hb⟩ := h (n+1)
  have nz : π ^ n * a ≠ 0 := ha ▸ hx
  have eq : a = π * b := mul_left_cancel₀ (left_ne_zero_of_mul nz)
    (by rw [ha,hb,pow_succ,mul_assoc])
  have bn : b ≠ 0 := right_ne_zero_of_mul (show π * b ≠ 0 by
    rw [← eq]; exact right_ne_zero_of_mul nz)
  exact min b ⟨n+1,hb.symm⟩ ⟨bn,π,hπ,eq.trans (mul_comm _ _)⟩

/-- Neighbourhood and continuity assumptions on the scalar complex. -/
structure Base (π : R) (χ : G →* R) (N : G → Filter G) : Prop where
  mul : MulCont N
  point : ∀ g, pure g ≤ N g
  character : (fun g => χ g) ∈ adic π N

/-- Continuous scalar two-cochains in the uniformizer topology. -/
def adic₂ (π : R) (N : G → Filter G) : Submodule R (G → G → R) where
  carrier := {z | ∀ g h (m : ℕ), ∃ U ∈ N g, ∃ V ∈ N h,
    ∀ a ∈ U, ∀ b ∈ V, π ^ m ∣ z a b - z g h}
  zero_mem' := by
    intro g h m
    exact ⟨_,univ_mem,_,univ_mem,fun _ _ _ _ => by simp⟩
  add_mem' := by
    intro x y hx hy g h m
    obtain ⟨U,hu,V,hv,e⟩ := hx g h m
    obtain ⟨P,hp,Q,hq,d⟩ := hy g h m
    refine ⟨_,inter_mem hu hp,_,inter_mem hv hq,?_⟩
    intro a ha b hb
    rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,add_sub_add_comm]
    exact dvd_add (e a ha.1 b hb.1) (d a ha.2 b hb.2)
  smul_mem' := by
    intro r x hx g h m
    obtain ⟨U,hu,V,hv,e⟩ := hx g h m
    refine ⟨U,hu,V,hv,?_⟩
    intro a ha b hb
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (e a ha b hb) r

def differential₁ (χ : G →* R) : (G → R) →ₗ[R] (G → G → R) where
  toFun := s1 χ
  map_add' x y := by
    funext g h
    simp only [s1,Pi.add_apply,mul_add]
    abel
  map_smul' r x := by
    funext g h
    simp only [s1,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,mul_sub]
    rw [mul_left_comm]

def differential₂ (χ : G →* R) : (G → G → R) →ₗ[R] (G → G → G → R) where
  toFun := s2 χ
  map_add' x y := by
    funext g h i
    simp only [s2,Boundary.d₂,Pi.add_apply,mul_add]
    abel
  map_smul' r x := by
    funext g h i
    simp only [s2,Boundary.d₂,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,mul_sub]
    rw [mul_left_comm]

def cycles₂ (π : R) (χ : G →* R) (N : G → Filter G) : Submodule R (G → G → R) :=
  adic₂ π N ⊓ LinearMap.ker (differential₂ χ)

def boundaries₂ (π : R) (χ : G →* R) (N : G → Filter G) :
    Submodule R (cycles₂ π χ N) :=
  ((adic π N).map (differential₁ χ)).comap (cycles₂ π χ N).subtype

abbrev H₂ (π : R) (χ : G →* R) (N : G → Filter G) :=
  cycles₂ π χ N ⧸ boundaries₂ π χ N

theorem class_zero (z : cycles₂ π χ N) :
    (boundaries₂ π χ N).mkQ z = 0 ↔ ∃ b ∈ adic π N, s1 χ b = z.val :=
  Submodule.Quotient.mk_eq_zero _

namespace Base
variable (B : Base π χ N)

include B in
theorem boundary {b : G → R} (hb : b ∈ adic π N) :
    s1 χ b ∈ cycles₂ π χ N := by
  constructor
  · intro g h m
    obtain ⟨P,hP,Q,hQ,pq⟩ := B.mul g h _ (hb (g*h) m)
    refine ⟨_,inter_mem hP ((B.character g m).and (hb g m)),
      _,inter_mem hQ (hb h m),?_⟩
    intro a ha c hc
    have h₁ : π ^ m ∣ χ a - χ g := ha.2.1
    have h₂ : π ^ m ∣ b a - b g := ha.2.2
    have h₃ : π ^ m ∣ b c - b h := hc.2
    have h₄ : π ^ m ∣ b (a*c) - b (g*h) := pq a ha.1 c hc.1
    rw [show s1 χ b a c - s1 χ b g h =
      ((χ a - χ g) * b c + χ g * (b c - b h)) - (b (a*c) - b (g*h)) + (b a - b g)
      by unfold s1; ring]
    exact dvd_add (dvd_sub (dvd_add (dvd_mul_of_dvd_left h₁ _)
      (dvd_mul_of_dvd_right h₃ _)) h₄) h₂
  · change s2 χ (s1 χ b) = 0
    funext g h i
    simp only [s2,Boundary.d₂,s1,map_mul,mul_assoc,Pi.zero_apply,mul_add,mul_sub]
    abel

end Base

section Integral
variable [IsDomain R]

/-- Division on continuous cocycles uses pointwise divisibility only. -/
theorem divide (nz : π ≠ 0) (m : ℕ) (z : cycles₂ π χ N)
    (h : ∀ g i, π ^ m ∣ z.val g i) :
    ∃ w : cycles₂ π χ N, z = π ^ m • w := by
  choose w hw using h
  have eq : z.val = π ^ m • w := funext fun g => funext (hw g)
  have cont : w ∈ adic₂ π N := by
    intro g i n
    obtain ⟨P,hP,Q,hQ,pq⟩ := z.property.1 g i (m+n)
    refine ⟨P,hP,Q,hQ,?_⟩
    intro a ha b hb
    have e := pq a ha b hb
    rwa [pow_add,hw,hw,← mul_sub,mul_dvd_mul_iff_left (pow_ne_zero m nz)] at e
  have closed : differential₂ χ z.val = 0 := z.property.2
  rw [eq,map_smul] at closed
  have dw : differential₂ χ w = 0 := by
    funext g i j
    apply mul_left_cancel₀ (pow_ne_zero m nz)
    rw [Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,mul_zero]
    exact congrFun (congrFun (congrFun closed g) i) j
  exact ⟨⟨w,cont,dw⟩,Subtype.ext eq⟩

omit [Group G] [IsDomain R] in
/-- Local constancy at one finite level suffices for an integral
continuous lift. The section used here need not be additive. -/
theorem lift_lc {S : Type*} [CommRing S] (ρ : R →+* S)
    (onto : Function.Surjective ρ) {b : G → S} (hb : LC₁ N b) :
    ∃ a ∈ adic π N, ∀ g, ρ (a g) = b g := by
  choose lift hl using onto
  refine ⟨lift ∘ b,?_,fun g => hl (b g)⟩
  intro g m
  exact (hb g).mono fun i e => ⟨0,by simp [e]⟩

/-- One finite congruence gives divisibility of the actual integral class. -/
theorem divisible (B : Base π χ N) (nz : π ≠ 0) (m : ℕ) (z : cycles₂ π χ N)
    {S : Type*} [CommRing S] (ρ : R →+* S) (onto : Function.Surjective ρ)
    (ker : ∀ x, ρ x = 0 → π ^ m ∣ x) (b : G → S) (hb : LC₁ N b)
    (h : s1 (ρ.toMonoidHom.comp χ) b = fun g i => ρ (z.val g i)) :
    ∃ w : H₂ π χ N, (boundaries₂ π χ N).mkQ z = π ^ m • w := by
  obtain ⟨a,ha,ea⟩ := lift_lc (π := π) ρ onto hb
  let c : cycles₂ π χ N := ⟨s1 χ a,B.boundary ha⟩
  obtain ⟨w,hw⟩ := divide nz m (z-c) (by
    intro g i
    apply ker
    change ρ (z.val g i - s1 χ a g i) = 0
    rw [map_sub,sub_eq_zero]
    have eq := congrFun (congrFun h g) i
    simpa only [s1,map_sub,map_add,map_mul,ea,MonoidHom.comp_apply,
      RingHom.toMonoidHom_eq_coe] using! eq.symm)
  have zero : (boundaries₂ π χ N).mkQ c = 0 :=
    (class_zero c).mpr ⟨a,ha,rfl⟩
  exact ⟨(boundaries₂ π χ N).mkQ w,by rw [← map_smul,← hw,map_sub,zero,sub_zero]⟩

/-- A local invariant embedding in the coefficient DVR supplies both
torsion-freeness and separation. No unit condition on the index. -/
theorem descend [WfDvdMonoid R] (hπ : ¬ IsUnit π)
    (inv : H₂ π χ N →ₗ[R] R) (inj : Function.Injective inv)
    (z : cycles₂ π χ N) {r : R} (hr : r ≠ 0)
    (h : ∀ m : ℕ, ∃ w : H₂ π χ N,
      (boundaries₂ π χ N).mkQ (r • z) = π ^ m • w) :
    ∃ b ∈ adic π N, s1 χ b = z.val := by
  have zero : inv ((boundaries₂ π χ N).mkQ (r • z)) = 0 := by
    apply separated hπ
    intro m
    obtain ⟨w,hw⟩ := h m
    exact ⟨inv w,by rw [hw,map_smul,smul_eq_mul]⟩
  rw [map_smul,map_smul,smul_eq_mul] at zero
  exact (class_zero z).mp (inj ((mul_eq_zero.mp zero).resolve_left hr |>.trans
    (map_zero inv).symm))

end Integral
end Selmer.WeilLocal

#print axioms Selmer.WeilLocal.separated
#print axioms Selmer.WeilLocal.Base.boundary
#print axioms Selmer.WeilLocal.divide
#print axioms Selmer.WeilLocal.divisible
#print axioms Selmer.WeilLocal.descend
