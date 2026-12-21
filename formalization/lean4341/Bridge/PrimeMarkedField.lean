import Bridge.PrimeMarkedInvariant
import OAI.NumberTheory.Transcendence.Arith.Local.FiniteLevel

/-!
# The Galois field of the finite recording

Cut out the field directly by the entire kernel, including auxiliary
coordinates. This gives faithfulness on every actual decomposition
image. Only after this step do we adjoin the local degree component.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}


open ECPoints.Global.NorthBridge Selmer.KummerAction
open Selmer.CochainLift Selmer.ActionSwitch
variable {Γ F : Type} [Field F] [Group Γ]
  {π : GKS (supQ s) →* Γ} {D : Roots (ZMod p) F} {L : Γ →* (F →+* F)}

namespace FieldModel

def quotient (π : GKS (supQ s) →* Γ) : GK Bottom →* Γ :=
  π.comp (QuotientGroup.mk' (ramKernel (supQ s)))

lemma onto (h : Surjective π) : Surjective (quotient π) :=
  h.comp (QuotientGroup.mk'_surjective _)

lemma open_kernel (l : LC₁ (𝓝) π) : IsOpen ((quotient π).ker : Set (GK Bottom)) := by
  have c : IsLocallyConstant π := (IsLocallyConstant.iff_eventually_eq _).mpr l
  exact (c.comp_continuous (show Continuous (QuotientGroup.mk' (ramKernel (supQ s))) from QuotientGroup.continuous_mk)) {1}

structure Model (π : GKS (supQ s) →* Γ) where
  K : IntermediateField ℚ ℂ
  [nf : NumberField K]
  eq : GKrel Bottom K = (quotient π).ker
  sur : Surjective π

attribute [instance] Model.nf

def choose (π : GKS (supQ s) →* Γ) (h : Surjective π) (l : LC₁ (𝓝) π) : Model π :=
  let t := exists_GKrel_eq (quotient π).ker (open_kernel l)
  { K := t.choose, nf := t.choose_spec.1, eq := t.choose_spec.2.2, sur := h }

namespace Model
variable (B : Model π)

instance norm : (GKrel Bottom B.K).Normal := by rw [B.eq]; infer_instance

lemma le_field : Bottom ≤ B.K := bot_le

/-- The quotient acts by actual field automorphisms. -/
def galois : letI := incAlg B.le_field; Γ →* Gal(B.K/Bottom) :=
  letI := incAlg B.le_field
  (quotient π).liftOfSurjective (onto B.sur)
    ⟨restrictRel B.le_field,by rw [ker_restrictRel,B.eq]⟩

theorem galois_apply (g : GK Bottom) :
    letI := incAlg B.le_field
    B.galois (quotient π g) = restrictRel B.le_field g := by
  let := incAlg B.le_field
  simp [galois]

def action : Γ →* (B.K →+* B.K) :=
  letI := incAlg B.le_field
  { toFun := fun g => (B.galois g).toRingEquiv.toRingHom
    map_one' := by rw [map_one]; rfl
    map_mul' := fun g h => by rw [map_mul]; rfl }

theorem act (g : GQ) (x : B.K) :
    inclAlg B.K (B.action (π (Detection.pi s g)) x) = g (inclAlg B.K x) := by
  let := incAlg B.le_field
  change inclAlg B.K (B.galois (quotient π (Detection.bottom g)) x) = _
  rw [B.galois_apply]
  exact inclAlg_restrictRel B.le_field _ _

theorem faithful : Injective B.action := by
  intro a b e
  obtain ⟨g,rfl⟩ := onto B.sur a
  obtain ⟨h,rfl⟩ := onto B.sur b
  let := incAlg B.le_field
  have he : restrictRel B.le_field g = restrictRel B.le_field h := by
    rw [← B.galois_apply,← B.galois_apply]
    exact AlgEquiv.ext fun x => DFunLike.congr_fun e x
  rw [← MonoidHom.div_mem_ker_iff,ker_restrictRel,B.eq,MonoidHom.div_mem_ker_iff] at he
  exact he

/-- A point of the algebraic closure belongs to the recorded field
exactly when all elements of the kernel fix it. -/
theorem mem (x : qbar) : (x : ℂ) ∈ B.K ↔
    ∀ g : GQ, π (Detection.pi s g) = 1 → g x = x := by
  rw [← forall_GK_apply_eq_iff]
  have eq (g : GQ) : g ∈ GK B.K ↔ π (Detection.pi s g) = 1 := by
    change Detection.bottom g ∈ GKrel Bottom B.K ↔ _
    rw [B.eq]
    rfl
  simp only [eq]

def element {x : qbar} (h : ∀ g : GQ, π (Detection.pi s g) = 1 → g x = x) : B.K :=
  ⟨x.val,(B.mem x).mpr h⟩

lemma element_apply {x : qbar} (h : ∀ g : GQ, π (Detection.pi s g) = 1 → g x = x) :
    inclAlg B.K (B.element h) = x := rfl

variable (mu : ∀ g : GQ, π (Detection.pi s g) = 1 → g (tateRoot p.val) = tateRoot p.val)

include mu in
theorem inverse (g : GQ) (hg : π (Detection.pi s g) = 1) :
    g (tateChar p (-1)) = tateChar p (-1) := by
  rw [AddChar.map_neg_eq_inv,tateChar_one,map_inv₀,mu g hg]

def rootsOfUnity : Roots (ZMod p) B.K :=
  roots p (B.element (inverse mu)) (by
    apply (inclAlg B.K).injective
    rw [map_pow,B.element_apply,tateChar_pow,map_one])
    (fun e => inverse_ne p ((B.element_apply (inverse mu)).symm.trans
      ((congrArg (inclAlg B.K) e).trans (map_one _))))

def realization : Realization π (B.rootsOfUnity mu) B.action where
  j := inclAlg B.K
  dp := rfl
  hu := rfl
  act := B.act

end Model
end FieldModel
end ECPoints.Global.Prime.Excision.Marked

#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.choose
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Model.faithful
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Model.realization
