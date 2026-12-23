import MRChecks.Translation
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Fintype.BigOperators

/-!
# Old residual localizations at one new prime

The sampled group element belongs to a specified fiber of the restriction
to a fixed field. Over the kernel, the scalar evaluations are additive.
Independence is imposed on the restrictions, and the Frobenius in the
fixed field may be any element. Counting takes place in the finite model.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Evaluation

open Finset MRChecks.Translation

variable {p d : ℕ} [Fact p.Prime] {G H : Type} [Group G] [Group H]

/-- An annihilator test for *any* system of additive translations. -/
theorem onto {Ω : Type} (F : Ω → Fin d → ZMod p)
    (L : G → Fin d → ZMod p) (φ : G →* H)
    (moves : ∀ g ∈ φ.ker, L g ∈ translations F)
    (ind : ∀ w : Fin d → ZMod p, (∀ g ∈ φ.ker, ∑ i, w i * L g i = 0) → w = 0)
    (a : Fin d → ZMod p) : a ∈ translations F := by
  let S := AddSubgroup.toZModSubmodule p (translations F)
  change a ∈ S
  by_contra hn
  obtain ⟨f,hf,hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let w : Fin d → ZMod p := fun i => f (Pi.single i 1)
  have zero : w = 0 := by
    apply ind
    intro g hg
    have he : f (L g) ∈ S.map f :=
      Submodule.mem_map_of_mem (show L g ∈ S from moves g hg)
    rw [hmap,Submodule.mem_bot,decompose f] at he
    exact he
  apply hf
  rw [decompose f]
  exact sum_eq_zero fun i _ => by
    have h : f (Pi.single i 1) = 0 := congrFun zero i
    rw [h,zero_mul]

theorem kernel_translates (φ : G →* H) (b : H) (L : G → Fin d → ZMod p)
    (add : ∀ g ∈ φ.ker, ∀ h, L (g*h) = L g + L h)
    (ind : ∀ w : Fin d → ZMod p, (∀ g ∈ φ.ker, ∑ i, w i * L g i = 0) → w = 0)
    (a : Fin d → ZMod p) :
    a ∈ translations (fun x : {g : G // φ g = b} => L x.val) := by
  refine onto _ L φ ?_ ind a
  intro g hg
  have one := MonoidHom.mem_ker.mp hg
  let e : Equiv.Perm {x : G // φ x = b} :=
    { toFun := fun x => ⟨g*x.val,by rw [map_mul,one,one_mul,x.property]⟩
      invFun := fun x => ⟨g⁻¹*x.val,by rw [map_mul,map_inv,one,inv_one,one_mul,x.property]⟩
      left_inv := fun x => Subtype.ext (inv_mul_cancel_left g x.val)
      right_inv := fun x => Subtype.ext (mul_inv_cancel_left g x.val) }
  refine ⟨e,?_⟩
  intro s
  exact (add g hg s.val).trans (add_comm _ _)

theorem count {Ω : Type} [Finite Ω] (F : Ω → Fin d → ZMod p)
    (trans : ∀ a, a ∈ translations F) (b : Fin d → ZMod p) :
    Nat.card Ω = p^d * Nat.card {x // F x = b} := by
  classical
  let _ := Fintype.ofFinite Ω
  have eq (a : Fin d → ZMod p) :
      Fintype.card {x // F x = a} = Fintype.card {x // F x = b} := by
    simpa only [Nat.card_eq_fintype_card] using same_sizes F a b (trans _)
  have card : Fintype.card (Fin d → ZMod p) = p^d := by
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    ← Fintype.card_congr (Equiv.sigmaFiberEquiv F), Fintype.card_sigma]
  simp only [eq,sum_const,card_univ,card,smul_eq_mul]

/-- On every Frobenius fiber the probability of an all-zero row of d
independent scalar tests is exactly 1 / p^d when that fiber is nonempty. -/
theorem zero_row [Finite G] (φ : G →* H) (b : H) (L : G → Fin d → ZMod p)
    (add : ∀ g ∈ φ.ker, ∀ h, L (g*h) = L g + L h)
    (ind : ∀ w : Fin d → ZMod p, (∀ g ∈ φ.ker, ∑ i, w i * L g i = 0) → w = 0) :
    Nat.card {g : G // φ g = b} =
      p^d * Nat.card {x : {g : G // φ g = b} // L x.val = 0} :=
  count _ (kernel_translates φ b L add ind) 0

end MRChecks.Evaluation
#print axioms MRChecks.Evaluation.zero_row
