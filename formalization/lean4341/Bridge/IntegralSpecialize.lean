import Bridge.IntegralCoefficients
import Selmer.FrameReduction

/-!
# Passing through the same group-ring matrix for all specializations

Reduction commutes with evaluation at any character. This gives an
integral presentation of every separated target once its finite
quotients have the prescribed specialized presentations.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace ECPoints.Global.Adic
open Function Filter Module Selmer Selmer.KummerPreimage Selmer.Duality
open Selmer.SwitchRing Selmer.Normalize Matrix
open scoped Classical

variable {J κ : Type} [CommRing J] [StarRing J] [Field κ]
  {p : ℕ} [NeZero p] (C : Cyclo.Data J κ p)
  {I ι : Type} [Fintype ι] [DecidableEq ι]
  (e : ι → Fin p)
local notation "G" => Switches ι p
local notation "R" => GroupRing J (G)

theorem specialize_map (x : GroupRing J (Switches ι p)) (m : ℕ) :
    C.fJ m (specialize C.root e x) =
      specialize (C.reduced_root m) e (coeffMap (G) (C.fJ m) x) := by
  induction x using SwitchRing.induction_on with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single g a =>
    rw [specialize,specialize,eval_term,coeffMap_term,eval_term,map_mul]
    exact congrArg (C.fJ m a * ·) (map_pow (C.fJ m) C.u (∑ i, g.toAdd i * e i).val)

theorem specialize_matrix (Δ : Matrix I I (R)) (m : ℕ) :
    (Δ.map (specialize C.root e)).map (C.fJ m) =
      (Δ.map (coeffMap (G) (C.fJ m))).map (specialize (C.reduced_root m) e) :=
  Matrix.ext fun i j => specialize_map C e (Δ i j) m

theorem residue_map (x : GroupRing J (Switches ι p)) {m : ℕ} (hm : 0 < m) :
    residue (G) C.ρ x = Frame.ρ C hm ι (coeffMap (G) (C.fJ m) x) := by
  induction x using SwitchRing.induction_on with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single g a =>
    rw [coeffMap_term]
    change C.ρ (SwitchRing.eval 1 (term g a)) = C.residue hm (SwitchRing.eval 1 (term g (C.fJ m a)))
    rw [eval_term,eval_term,MonoidHom.one_apply,MonoidHom.one_apply,mul_one,mul_one,
      C.residue_apply]

theorem residue_matrix (Δ : Matrix I I (R)) {m : ℕ} (hm : 0 < m) :
    Δ.map (residue (G) C.ρ) =
      (Δ.map (coeffMap (G) (C.fJ m))).map (Frame.ρ C hm ι) :=
  Matrix.ext fun i j => residue_map C (Δ i j) hm

variable {C}
  {A : ∀ n : ℕ, Matrix I I (Frame.B C (n+1) ι)}
  {Δ : Matrix I I (GroupRing J (Switches ι p))}

theorem Approximates.minimal (h : Approximates C A Δ)
    (red : ∀ n, (A n).map (Frame.ρ C (Nat.succ_pos n) ι) = 0) :
    Δ.map (residue (G) C.ρ) = 0 := by
  obtain ⟨n,Z,_,lo,hi⟩ := h 1
  rw [residue_matrix C Δ one_pos,← lo,← residue_matrix C Z one_pos,
    residue_matrix C Z (Nat.succ_pos n),hi,red]

theorem Approximates.present [Finite κ] [Fintype I] {M : Type*} [AddCommGroup M] [Module J M]
    (h : Approximates C A Δ) (c : Complete C.π) (sep : Separates C.π M)
    (spec : ∀ n, Presented C M (n+1) ((A n).map (specialize (C.reduced_root (n+1)) e))) :
    Nonempty (Coker (Δ.map (specialize C.root e)) ≃ₗ[J] M) := by
  apply coker_of_approximations C _ c sep
  intro k _
  obtain ⟨n,Z,le,lo,hi⟩ := h k
  exact ⟨n+1,Z.map (specialize C.root e),le,by rw [specialize_matrix,lo,specialize_matrix],
    by rw [specialize_matrix,hi]; exact spec n⟩

end ECPoints.Global.Adic

#print axioms ECPoints.Global.Adic.Approximates.minimal
#print axioms ECPoints.Global.Adic.Approximates.present
