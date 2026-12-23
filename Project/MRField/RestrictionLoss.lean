import MRChecks.Inflation
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Uniform inflation loss for actual cocycle representatives

The kernel of the map on the coefficient quotient is allowed as the
smaller space. No choice of a splitting of the group extension occurs.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace MRField.Detection
open MRChecks MRChecks.ScalarRows Module LinearMap
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Γ D : Type} [Group Γ] [Group D] {φ : Γ →* D}
    (S : Space p φ) (U : Submodule (ZMod p) S.H)

def project : S.E →ₗ[ZMod p] (Γ → S.H ⧸ U) :=
  LinearMap.pi fun g => U.mkQ.comp (S.x g)

def inflate : (D → S.H ⧸ U) →ₗ[ZMod p] (Γ → S.H ⧸ U) :=
  LinearMap.pi fun g => LinearMap.proj (φ g)

theorem factors {x : S.E} (h : ∀ g ∈ φ.ker, S.x g x ∈ U) :
    project S U x ∈ LinearMap.range (inflate S U (φ := φ)) := by
  have hv : Function.FactorsThrough (project S U x) φ := by
    intro g t he
    have hk : g*t⁻¹ ∈ φ.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
    have hi := S.cocycle (g*t⁻¹) t x
    rw [mul_assoc,inv_mul_cancel,mul_one,S.fixed _ hk] at hi
    change U.mkQ (S.x g x) = U.mkQ (S.x t x)
    rw [hi,map_add,show U.mkQ (S.x (g * t⁻¹) x) = 0 from
      (Submodule.Quotient.mk_eq_zero U).mpr (h _ hk),zero_add]
  obtain ⟨b,hb⟩ := (Function.factorsThrough_iff _).mp hv
  exact ⟨b,hb.symm⟩

theorem kernel_iff (x : S.E) : x ∈ (project S U).ker ↔ ∀ g, S.x g x ∈ U := by
  rw [mem_ker,funext_iff]
  exact forall_congr' fun _ => Submodule.Quotient.mk_eq_zero U

theorem dimension [Fintype D] [Module.Finite (ZMod p) S.H] :
    finrank (ZMod p) (D → S.H ⧸ U) ≤ Fintype.card D * finrank (ZMod p) S.H := by
  rw [finrank_pi_fintype]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_left _ (Submodule.finrank_quotient_le U)

theorem available [Fintype D] [Module.Finite (ZMod p) S.H]
    {d : ℕ} {M : ℝ} {lower : Set ℝ}
    (hm : d + (Fintype.card D : ℝ) * finrank (ZMod p) S.H ≤ M)
    (hl : ∀ U, stable S U → U ≠ ⊤ → (finrank (ZMod p) (project S U).ker : ℝ) ∈ lower) :
    Inflation.available S d M lower := by
  intro V hv hn
  refine ⟨{
    Small := (project S V).ker
    Quot := Γ → S.H ⧸ V
    Base := D → S.H ⧸ V
    project := project S V
    smaller := Submodule.subtype _
    inflate := inflate S V
    exact' := by rw [Submodule.range_subtype]
    van := fun _ h => factors S V h
    earlier := hl V hv hn
    room := ?_ }⟩
  exact le_trans (add_le_add le_rfl (by exact_mod_cast dimension S V)) hm

end MRField.Detection
#print axioms MRField.Detection.available
