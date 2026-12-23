import MRField.Release.Selmer.FibreSubgroupLocal

/-!
# Integral local classes and their two-term presentation

A lattice-valued cochain is continuous if it is locally constant modulo
every power of the uniformizer. We use that topology also when dividing
a congruence of integral cochains by a power of the uniformizer.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerControl
open Filter Bar FibreSubgroup

variable {R T G : Type*} [CommRing R] [AddCommGroup T] [Module R T]

def adic (π : R) (N : G → Filter G) : Submodule R (G → T) where
  carrier := {c | ∀ g (n : ℕ), ∀ᶠ h in N g, ∃ x : T, c h - c g = π ^ n • x}
  zero_mem' := fun _ _ => Eventually.of_forall fun _ => ⟨0,by simp⟩
  add_mem' := by
    intro a b ha hb g n
    apply ((ha g n).and (hb g n)).mono
    rintro h ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨x+y,by rw [Pi.add_apply,Pi.add_apply,smul_add,← hx,← hy]; abel⟩
  smul_mem' := by
    intro r a ha g n
    apply (ha g n).mono
    rintro h ⟨x,hx⟩
    exact ⟨r • x,by rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,hx,smul_comm]⟩

variable {π : R} {N : G → Filter G}

theorem power_injective (reg : Function.Injective (fun x : T => π • x)) (m : ℕ) :
    Function.Injective (fun x : T => π ^ m • x) := by
  induction m with
  | zero => simpa using! (Function.injective_id (α := T))
  | succ n ih =>
    intro x y h
    simp only [pow_succ',mul_smul] at h
    exact ih (reg h)

theorem continuous_div (reg : Function.Injective (fun x : T => π • x))
    (m : ℕ) (c : G → T) (h : π ^ m • c ∈ adic π N) : c ∈ adic π N := by
  intro g n
  apply (h g (m+n)).mono
  rintro i ⟨x,hx⟩
  refine ⟨x,power_injective reg m ?_⟩
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,pow_add,mul_smul] at hx
  exact hx

variable [Group G]

def Z (π : R) (L : G →* Module.End R T) (N : G → Filter G) : Submodule R (G → T) :=
  adic π N ⊓ LinearMap.ker (coboundary L)

def B (π : R) (L : G →* Module.End R T) (N : G → Filter G) :
    Submodule R (Z π L N) := (LinearMap.range (principal L)).comap (Z π L N).subtype

abbrev H (π : R) (L : G →* Module.End R T) (N : G → Filter G) := Z π L N ⧸ B π L N

variable {L : G →* Module.End R T}

/-- Lattice hypotheses, independent of the positive subcomplex. -/
structure Lattice (π : R) (L : G →* Module.End R T) (N : G → Filter G) : Prop where
  regular : Function.Injective (fun x : T => π • x)
  continuous : ∀ x, d0 L x ∈ adic π N
  fixed : ∀ x, (∀ g, L g x = x) → x = 0

namespace Lattice
variable (A : Lattice π L N)

def delta : T →ₗ[R] Z π L N :=
  (principal L).codRestrict _ fun x => ⟨A.continuous x,d1_d0 L x⟩

theorem principal_zero (x : T) : (B π L N).mkQ (A.delta x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩

theorem injective : Function.Injective A.delta := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact A.fixed x fun g => sub_eq_zero.mp (congrArg (fun z : Z π L N => z.val g) hx)

theorem kernel (z : Z π L N) :
    (B π L N).mkQ z = 0 ↔ ∃ x, A.delta x = z := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨x,h⟩ => ⟨x,Subtype.ext h⟩,fun ⟨x,h⟩ => ⟨x,congrArg Subtype.val h⟩⟩

include A in
/-- Pointwise divisibility of a continuous cocycle implies divisibility
inside the module of continuous cocycles. -/
theorem divide (m : ℕ) (z : Z π L N)
    (h : ∀ g, ∃ t, z.val g = π ^ m • t) : ∃ c : Z π L N, z = π ^ m • c := by
  choose c hc using h
  have e : z.val = π ^ m • c := funext hc
  have hz : coboundary L z.val = 0 := z.property.2
  rw [e,map_smul] at hz
  have closed : coboundary L c = 0 := by
    funext g i
    apply power_injective A.regular m
    change π ^ m • coboundary L c g i = π ^ m • (0 : T)
    rw [smul_zero]
    exact congrFun (congrFun hz g) i
  exact ⟨⟨c,continuous_div A.regular m c (e ▸ z.property.1),closed⟩,Subtype.ext e⟩

end Lattice

variable {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {P : Submodule R (H π L N)}

/-- A presentation of the integral Kummer subgroup. The only saturation
test concerns multiplication by π on the quotient of integral H¹. -/
structure Presentation (P : Submodule R (H π L N)) (X Y : Type*)
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] where
  d : X →ₗ[R] Y
  gen : Y →ₗ[R] P
  onto : Function.Surjective gen
  relations : ∀ y, gen y = 0 → ∃ x, d x = y
  zero : ∀ x, gen (d x) = 0
  saturated : ∀ c : H π L N, π • c ∈ P → c ∈ P

namespace Presentation

variable (D : Presentation P X Y)

include D in
theorem saturated_pow (m : ℕ) (z : H π L N) (hz : π ^ m • z ∈ P) : z ∈ P := by
  induction m with
  | zero => simpa using hz
  | succ n ih =>
    rw [pow_succ',mul_smul] at hz
    exact ih (D.saturated _ hz)

/-- A single choice of the integral cocycles and their primitives. -/
structure Lift (D : Presentation P X Y) (A : Lattice π L N) where
  a : X →ₗ[R] T
  b : Y →ₗ[R] Z π L N
  chain : ∀ x, A.delta (a x) = b (D.d x)
  represents : ∀ y, (B π L N).mkQ (b y) = (D.gen y).val

/-- Free generators allow one to lift the classes to actual continuous
cocycles. The primitives are then uniquely determined by H⁰ = 0. -/
def lift [Module.Projective R Y] (A : Lattice π L N) : D.Lift A := by
  let q := (B π L N).mkQ
  let e := Module.projective_lifting_property q (P.subtype ∘ₗ D.gen) (B π L N).mkQ_surjective
  let b := e.choose
  have hb (y : Y) : q (b y) = (D.gen y).val := LinearMap.congr_fun e.choose_spec y
  have h (x : X) : b (D.d x) ∈ LinearMap.range A.delta := by
    apply (A.kernel _).mp
    rw [hb,D.zero]
    rfl
  let i := LinearEquiv.ofInjective A.delta A.injective
  let a := i.symm.toLinearMap ∘ₗ (b ∘ₗ D.d).codRestrict _ h
  exact ⟨a,b,fun x => congrArg Subtype.val (i.apply_symm_apply ⟨_,h x⟩),hb⟩

end Presentation

end Selmer.KummerControl

#print axioms Selmer.KummerControl.continuous_div
#print axioms Selmer.KummerControl.Lattice.divide
#print axioms Selmer.KummerControl.Presentation.lift
