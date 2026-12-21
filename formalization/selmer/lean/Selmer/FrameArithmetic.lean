import Selmer.FrameWeil
import Selmer.FrameCharacter

/-!
# A signed frame from two columns of division points

The comparison below is checked on geometric points at each finite level.
The scalar u acts there by the root in the order. The entries of the
original matrix are read through representatives modulo π^n. The map from
the untwisted lattice is constructed from the two columns and its twisted
equivariance is deduced from the finite tests.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic
open Matrix Additive KummerPreimage KummerPreimage.Tower Normalize

variable {R T Γ : Type*} [CommRing R] [AddCommGroup T] [Module R T] [Group Γ]
  (b : (Two → R) ≃ₗ[R] T) (L : Γ →* Module.End R T)
  {J k A : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  {p : ℕ} {C : Cyclo.Data J k p} (f : R →+* J)
  [AddCommGroup A] [Module C.order A]
  {N : Γ → Filter Γ} {M : Γ →* AddMonoid.End A}
  (D : C.Geometric M N Two) (u : Two → D.T)

def fromColumns : T →ₛₗ[f] D.T :=
  (Fintype.linearCombination J u).comp ((mapVector f).comp b.symm.toLinearMap)

theorem fromColumns_eq (t : T) :
    fromColumns b f D u t = ∑ i, f (b.symm t i) • u i := by
  change Fintype.linearCombination J u (f ∘ b.symm t) = _
  rw [Fintype.linearCombination_apply]
  rfl

theorem column (i : Two) :
    fromColumns b f D u (b (Pi.single i 1)) = u i := by
  rw [fromColumns_eq,b.symm_apply_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,map_one,one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,map_zero,zero_smul]

variable [NeZero p] (χ : Additive Γ →+ Fin p)

/-- Only values of geometric points are compared. -/
def ColumnsAgree : Prop :=
  ∀ (g : Γ) (i : Two) (n : ℕ), M g ((u i).val n) =
    C.rootInOrder ^ (-(χ (ofMul g))).val •
      ∑ j, D.O.approx n (baseMatrices L b f g j i) • (u j).val n

theorem column_action (agree : ColumnsAgree b L f D u χ) (g : Γ) (i : Two) :
    D.action g (u i) =
      negative C χ g • fromColumns b f D u (L g (b (Pi.single i 1))) := by
  apply Subtype.ext
  funext n
  have hz : negative C χ g = D.O.f (C.rootInOrder ^ (-(χ (ofMul g))).val) := by
    rw [map_pow]
    rfl
  rw [hz,D.O.scalar_order,fromColumns_eq]
  change M g ((u i).val n) = C.rootInOrder ^ (-(χ (ofMul g))).val • D.O.atLevel n
    (∑ j, f (b.symm (L g (b (Pi.single i 1))) j) • u j)
  rw [map_sum]
  exact agree g i n

theorem compare (agree : ColumnsAgree b L f D u χ) (g : Γ) (t : T) :
    D.action g (fromColumns b f D u t) =
      negative C χ g • fromColumns b f D u (L g t) := by
  obtain ⟨x,rfl⟩ := b.surjective t
  rw [expand_two b x]
  simp only [map_add,map_smul,map_smulₛₗ,column,column_action b L f D u χ agree]
  rw [smul_add,smul_comm (negative C χ g),smul_comm (negative C χ g)]


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 3000000 in
/-- One frame, compatible with the first kernel and the twisted action, gives
the signed formula for all vectors of arithmetic characters. The conditions
on the two sequences are independent of the switches and precision. -/
theorem of_columns [IsDomain R] (P : T →ₗ[R] T →ₗ[R] R)
    (alt : ∀ x, P x x = 0) (nz : ∃ x y, P x y ≠ 0) (d : Γ →* R)
    (equiv : ∀ g x y, P (L g x) (L g y) = d g * P x y)
    (fixed : ∀ x, star (f x) = f x)
    (first : ∀ i, (u i).val 1 = (D.first (Pi.single i 1)).val)
    (agree : ColumnsAgree b L f D u χ) :
    let B₀ := baseMatrices L b f
    let a := baseline C χ B₀
    ∃ E : (Two → J) ≃ₗ[J] D.T, D.frameMatrix E = a ∧
      HasDet a (f.toMonoidHom.comp d) ∧
      (∀ i, E (Pi.single i 1) = u i) ∧
      (∀ x, D.tower.t 1 (E x) = (D.first (C.ρ ∘ x)).val) ∧
      ∃ act : ∀ g x, E (a g *ᵥ x) = D.action g (E x),
      ∀ (ψ : ι → Additive Γ →+ Fin p) (e : ι → Fin p) (g : Γ),
      reduce (baseline C (total χ ψ e) B₀) C.ρ g = reduce B₀ C.ρ g ∧
      (∀ x : Two → J, specialized a (ν ψ) (character C.root e) g x =
        negative C (total χ ψ e) g • (B₀ g *ᵥ x)) ∧
      ∀ m : ℕ,
      (∀ x : Two → Frame.B C m ι,
        vector (character (C.reduced_root m) e)
          (universal (reduce a (C.fJ m)) (ν ψ) g x) =
        C.fJ m (negative C (total χ ψ e) g) •
          (reduce B₀ (C.fJ m) g *ᵥ vector (character (C.reduced_root m) e) x)) ∧
      (let c := D.frameAt_compatible E a act
       ∀ (n : ℕ) (x : Two → J),
        (geometricLayers c (atLevel C a (ν ψ) m)
          (atResidue C a)).twisted (character C.root e) g (pointAt c n x) =
        pointAt c n (negative C (total χ ψ e) g • (B₀ g *ᵥ x))) := by
  have hf : ∀ i, D.tower.t 1 (fromColumns b f D u (b (Pi.single i 1))) =
      (D.first (Pi.single i 1)).val := fun i => by rw [column]; exact first i
  obtain ⟨E,hE,det,act,he,hfirst⟩ := weil_frame b L P alt f D (fromColumns b f D u)
    nz d equiv fixed hf (negative C χ) (negative_unitary C χ) (compare b L f D u χ agree)
  have matrix := baseline_eq C χ (baseMatrices L b f) hE
  rw [matrix] at det act
  refine ⟨E,matrix,det,?_,hfirst,act,?_⟩
  · intro i
    have hi : Pi.single i (1 : J) = f ∘ Pi.single i (1 : R) := by
      funext j
      by_cases h : j = i <;> simp [Pi.single_apply,h]
    rw [hi,he,column]
  · intro ψ e g
    exact ⟨residual_total C χ ψ _ e g,integral_total C χ ψ _ e g,fun m =>
      ⟨universal_total C χ ψ _ e m g,fun n x =>
        divisible_total C χ ψ _ e (D.frameAt_compatible E _ act) m n g x⟩⟩

end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.compare
#print axioms Selmer.SwitchRing.Frame.Arithmetic.of_columns
