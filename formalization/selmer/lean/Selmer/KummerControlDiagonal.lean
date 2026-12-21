import Selmer.KummerControlShort

/-!
# Free and cyclic local Kummer summands

A decomposition of the integral Kummer subgroup and an injection of the
quotient of H¹ into a module without π-torsion give the entire integral
two-term model. Arbitrary finite levels use the same chosen lifts.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerControl
open Filter Bar FibreSubgroup ContinuousFibre

variable {R T G : Type*} [CommRing R] [AddCommGroup T] [Module R T] [Group G]
  {π : R} {L : G →* Module.End R T} {N : G → Filter G}
  {P : Submodule R (H π L N)} {I J : Type*}

theorem saturated_of_embedding {M : Type*} [AddCommGroup M] [Module R M]
    (j : (H π L N ⧸ P) →ₗ[R] M) (inj : Function.Injective j)
    (reg : Function.Injective (fun x : M => π • x))
    (c : H π L N) (hc : π • c ∈ P) : c ∈ P := by
  have h : P.mkQ (π • c) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hc
  apply (Submodule.Quotient.mk_eq_zero P).mp
  apply inj
  apply reg
  change π • j (P.mkQ c) = π • j 0
  rw [← map_smul,← map_smul,h,map_zero,smul_zero]

namespace Diagonal

/-- Each exponent n i + 1 is positive. -/
abbrev cyclic (π : R) (n : I → ℕ) (i : I) :=
  R ⧸ Ideal.span ({π ^ (n i + 1)} : Set R)

abbrev group (π : R) (n : I → ℕ) (J : Type*) := (J → R) × (∀ i, cyclic π n i)

def project (π : R) (n : I → ℕ) (J : Type*) :
    ((J → R) × (I → R)) →ₗ[R] group π n J where
  toFun v := (v.1,fun i => Ideal.Quotient.mk _ (v.2 i))
  map_add' _ _ := Prod.ext rfl (funext fun _ => map_add (Ideal.Quotient.mk _) _ _)
  map_smul' _ _ := Prod.ext rfl (funext fun _ => map_mul (Ideal.Quotient.mk _) _ _)

theorem surjective (π : R) (n : I → ℕ) (J : Type*) :
    Function.Surjective (project π n J) := by
  intro x
  choose y hy using fun i => Ideal.Quotient.mk_surjective (x.2 i)
  exact ⟨(x.1,y),Prod.ext rfl (funext hy)⟩

def relations (π : R) (n : I → ℕ) (J : Type*) :
    (I → R) →ₗ[R] ((J → R) × (I → R)) where
  toFun v := (0,fun i => π ^ (n i + 1) * v i)
  map_add' _ _ := Prod.ext (zero_add _).symm (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := Prod.ext (smul_zero _).symm (funext fun _ => mul_left_comm _ _ _)

theorem kernel (π : R) (n : I → ℕ) (J : Type*) (x : (J → R) × (I → R)) :
    project π n J x = 0 ↔ ∃ y, relations π n J y = x := by
  constructor
  · intro h
    have e (i : I) : π ^ (n i + 1) ∣ x.2 i := by
      rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
      exact congrFun (congrArg Prod.snd h) i
    choose y hy using e
    exact ⟨y,Prod.ext (congrArg Prod.fst h).symm (funext fun i => (hy i).symm)⟩
  · rintro ⟨y,rfl⟩
    refine Prod.ext rfl (funext fun i => ?_)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨y i,rfl⟩)

variable (n : I → ℕ) (e : P ≃ₗ[R] group π n J)
    (sat : ∀ c : H π L N, π • c ∈ P → c ∈ P)

def presentation : Presentation P (I → R) ((J → R) × (I → R)) where
  d := relations π n J
  gen := e.symm.toLinearMap ∘ₗ project π n J
  onto := e.symm.surjective.comp (surjective π n J)
  relations x hx := (kernel π n J x).mp
    (e.symm.injective (hx.trans (map_zero e.symm).symm))
  zero x := by
    change e.symm (project π n J (relations π n J x)) = 0
    rw [(kernel π n J _).mpr ⟨x,rfl⟩,map_zero]
  saturated := sat

theorem minimal (reg : Function.Injective (fun x : R => π • x)) :
    (presentation n e sat).Minimal := by
  constructor
  · intro x y h
    exact funext fun i => power_injective reg (n i + 1)
      (congrFun (congrArg Prod.snd h) i)
  · intro x
    refine ⟨(0,fun i => π ^ n i * x i),Prod.ext (smul_zero _).symm ?_⟩
    funext i
    change π ^ (n i + 1) * x i = π * (π ^ n i * x i)
    rw [pow_succ',mul_assoc]

variable [Fintype I] [Fintype J] (A : Lattice π L N)

def lift := (presentation n e sat).lift A

variable {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
    {L' : G →* Module.End S V} {m : ℕ}

/-- One integral choice supplies the local comparison at every power. -/
theorem atPlace (Q : Level π m L L') :
    AtPlace ((lift n e sat A).positive Q) :=
  (lift n e sat A).atPlace Q

end Diagonal
end Selmer.KummerControl

#print axioms Selmer.KummerControl.saturated_of_embedding
#print axioms Selmer.KummerControl.Diagonal.presentation
#print axioms Selmer.KummerControl.Diagonal.minimal
#print axioms Selmer.KummerControl.Diagonal.atPlace
