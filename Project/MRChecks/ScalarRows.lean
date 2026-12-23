import MRChecks.Rows
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Scalar restrictions of a possibly reducible residual module

Use a linear choice of cocycle representative on the old global space.
The absolute group can be infinite. Only its images on finitely many
chosen classes have to be sampled. The kernel of the fixed field action
is normal even for a nonabelian image.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.ScalarRows
open Module LinearMap

variable {p d : ℕ} [Fact p.Prime] {Γ B : Type} [Group Γ] [Group B] {φ : Γ →* B}

structure Space (p : ℕ) [Fact p.Prime] (φ : Γ →* B) where
  H : Type
  E : Type
  [av : AddCommGroup H]
  [ae : AddCommGroup E]
  [mv : Module (ZMod p) H]
  [me : Module (ZMod p) E]
  [fe : FiniteDimensional (ZMod p) E]
  ρ : Γ → Module.End (ZMod p) H
  prod : ∀ g h x, ρ g (ρ h x) = ρ (g*h) x
  fixed : ∀ g ∈ φ.ker, ∀ x, ρ g x = x
  x : Γ → E →ₗ[ZMod p] H
  cocycle : ∀ g h a, x (g*h) a = x g a + ρ g (x h a)

attribute [instance] Space.av Space.ae Space.mv Space.me Space.fe
variable (S : Space p φ)

abbrev Functional := S.H →ₗ[ZMod p] ZMod p
def restricted (χ : Functional S) : S.E →ₗ[ZMod p] (φ.ker → ZMod p) :=
  LinearMap.pi (fun g => χ.comp (S.x g.val))

def rows (χ : Functional S) (e : Fin d → S.E) (g : Γ) (i : Fin d) := χ (S.x g (e i))

theorem add (χ : Functional S) (e : Fin d → S.E) {g : Γ} (hg : g ∈ φ.ker) (h : Γ) :
    rows S χ e (g*h) = rows S χ e g + rows S χ e h := by
  funext i
  simp only [rows,S.cocycle,S.fixed g hg,map_add,Pi.add_apply]

theorem conjugate {g : Γ} (hg : g ∈ φ.ker) (k : Γ) (e : S.E) :
    S.x (k*g*k⁻¹) e = S.ρ k (S.x g e) := by
  have one : k*g*k⁻¹ ∈ φ.ker := by
    simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp hg]
  have h := S.cocycle (k*g*k⁻¹) k e
  rw [mul_assoc,inv_mul_cancel,mul_one,S.cocycle k g,S.fixed _ one] at h
  exact add_right_cancel ((add_comm _ _).trans h).symm

def stable (U : Submodule (ZMod p) S.H) := ∀ k v, v ∈ U → S.ρ k v ∈ U

def core (χ : Functional S) : Submodule (ZMod p) S.H where
  carrier := {v | ∀ k, χ (S.ρ k v) = 0}
  zero_mem' := fun _ => by simp
  add_mem' := by
    intro u v hu hv k
    rw [map_add,map_add,hu k,hv k,zero_add]
  smul_mem' := by
    intro a v hv k
    rw [map_smul,map_smul,hv k,smul_zero]

theorem invariant (χ : Functional S) : stable S (core S χ) :=
  fun k v hv h => by rw [S.prod]; exact hv (h*k)

theorem proper {χ : Functional S} (ne : χ ≠ 0) : core S χ ≠ ⊤ := by
  intro eq
  apply ne
  ext v
  have h : v ∈ core S χ := eq.symm ▸ Submodule.mem_top
  exact (congrArg χ (S.fixed 1 (one_mem _) v)).symm.trans (h 1)

theorem factors (χ : Functional S) {e : S.E} (van : e ∈ ker (restricted S χ))
    {g : Γ} (hg : g ∈ φ.ker) : S.x g e ∈ core S χ := by
  intro k
  have mem : k*g*k⁻¹ ∈ φ.ker := by
    simp [MonoidHom.mem_ker,MonoidHom.mem_ker.mp hg]
  rw [← conjugate S hg k e]
  exact congrFun (mem_ker.mp van) ⟨_,mem⟩

def independent (f : Γ → Fin d → ZMod p) (φ : Γ →* B) :=
  ∀ w : Fin d → ZMod p, (∀ g ∈ φ.ker, ∑ i, w i * f g i = 0) → w = 0

theorem select (χ : Functional S) (h : d ≤ finrank (ZMod p) (range (restricted S χ))) :
    ∃ e : Fin d → S.E, independent (rows S χ e) φ := by
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank h
  choose e he using fun i => (f i).property
  refine ⟨e,?_⟩
  intro w van
  have zero : ∑ i, w i • f i = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    funext g
    simp only [SetLike.val_smul,← he,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact van g.val g.property
  exact funext ((Fintype.linearIndependent_iff.mp hf) w zero)

end MRChecks.ScalarRows
#print axioms MRChecks.ScalarRows.factors
#print axioms MRChecks.ScalarRows.select
