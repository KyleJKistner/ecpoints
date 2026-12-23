import MRChecks.Scores
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# The diagonal and difference sequence for two lattices
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Quotients
open Submodule MRChecks.Ramified
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def down {P Q : Submodule R M} (h : P ≤ Q) : M ⧸ P →ₗ[R] M ⧸ Q :=
  P.mapQ Q LinearMap.id h

variable (P Q : Submodule R M)

def diag : M ⧸ (P ⊓ Q) →ₗ[R] (M ⧸ P) × (M ⧸ Q) :=
  (down inf_le_left).prod (down inf_le_right)

def diff : ((M ⧸ P) × (M ⧸ Q)) →ₗ[R] M ⧸ (P ⊔ Q) :=
  (down le_sup_left).comp (LinearMap.fst _ _ _) -
  (down le_sup_right).comp (LinearMap.snd _ _ _)

theorem inject : Function.Injective (diag P Q) := by
  intro x y h
  obtain ⟨a,rfl⟩ := (P ⊓ Q).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (P ⊓ Q).mkQ_surjective y
  apply (Submodule.Quotient.eq (p := P ⊓ Q)).mpr
  exact ⟨(Submodule.Quotient.eq (p := P)).mp (congrArg Prod.fst h),
    (Submodule.Quotient.eq (p := Q)).mp (congrArg Prod.snd h)⟩

theorem exactness :
    (diff P Q).toAddMonoidHom.ker = (diag P Q).toAddMonoidHom.range := by
  ext z
  constructor
  · rcases z with ⟨x,y⟩
    obtain ⟨a,rfl⟩ := P.mkQ_surjective x
    obtain ⟨b,rfl⟩ := Q.mkQ_surjective y
    intro h
    change (P ⊔ Q).mkQ a - (P ⊔ Q).mkQ b = 0 at h
    have ab := (Submodule.Quotient.eq (p := P ⊔ Q)).mp (sub_eq_zero.mp h)
    obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp ab
    refine ⟨(P ⊓ Q).mkQ (a-u),Prod.ext ?_ ?_⟩
    · apply (Submodule.Quotient.eq (p := P)).mpr
      change a - u - a ∈ P
      rw [show a - u - a = -u by abel]
      exact P.neg_mem hu
    · apply (Submodule.Quotient.eq (p := Q)).mpr
      change a - u - b ∈ Q
      rwa [show a-u-b = a-b-u by abel,← huv,add_sub_cancel_left]
  · rintro ⟨x,rfl⟩
    obtain ⟨a,rfl⟩ := (P ⊓ Q).mkQ_surjective x
    exact sub_self ((P ⊔ Q).mkQ a)

theorem onto : Function.Surjective (diff P Q) := by
  intro x
  obtain ⟨a,rfl⟩ := (P ⊔ Q).mkQ_surjective x
  refine ⟨(P.mkQ a,Q.mkQ 0),?_⟩
  change (P ⊔ Q).mkQ a - (P ⊔ Q).mkQ 0 = _
  rw [map_zero,sub_zero]

theorem score (G : Type) [Group G] [DistribMulAction G (M ⧸ (P ⊓ Q))]
    [DistribMulAction G ((M ⧸ P) × (M ⧸ Q))] [DistribMulAction G (M ⧸ (P ⊔ Q))]
    [Finite (fixed G (M ⧸ (P ⊓ Q)))] [Finite (fixed G (M ⧸ (P ⊔ Q)))]
    (ei : ∀ (g : G) a, diag P Q (g • a) = g • diag P Q a)
    (ed : ∀ (g : G) b, diff P Q (g • b) = g • diff P Q b)
    {p r s t u : ℕ} (hp : 1 < p)
    (meet : Nat.card (fixed G (M ⧸ (P ⊓ Q))) = p^r)
    (pair : Nat.card (fixed G ((M ⧸ P) × (M ⧸ Q))) = p^s * p^t)
    (join : Nat.card (fixed G (M ⧸ (P ⊔ Q))) = p^u) :
    s+t ≤ r+u :=
  Scores.inequality G (diag P Q).toAddMonoidHom (diff P Q).toAddMonoidHom
    ei ed (inject P Q) (exactness P Q) hp meet pair join

end MRChecks.Quotients
#print axioms MRChecks.Quotients.score
