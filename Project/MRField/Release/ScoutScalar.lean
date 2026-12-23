import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Matrix.Basic

/-!
A matrix lying in the complex span of known rational matrices
already lies in the required local span over its field of definition.
The argument is entrywise and needs no continuity of the embedding.
-/
noncomputable section
set_option autoImplicit false
namespace MRScout
open Matrix Submodule

theorem matrix_descend {k L m n : Type} [Field k] [Field L] (i : k →+* L)
    (U : Submodule k (Matrix m n k)) (s : Set (Matrix m n L)) (A : Matrix m n k)
    (lift : ∀ B ∈ s, ∃ T ∈ U, T.map i = B)
    (h : A.map i ∈ Submodule.span L s) : A ∈ U := by
  let := i.toAlgebra
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero (α := L))
  have scale (r : k) (c : L) : f (c * i r) = r * f c := by
    rw [mul_comm]
    exact f.map_smul r c
  have aux (B : Matrix m n L) (hb : B ∈ Submodule.span L s) :
      ∀ c : L, (c • B).map f ∈ U := by
    induction hb using Submodule.span_induction with
    | mem B hb =>
      obtain ⟨T,hT,rfl⟩ := lift B hb
      intro c
      have he : (c • T.map i).map f = f c • T := by
        ext u v
        change f (c * i (T u v)) = f c * T u v
        rw [scale, mul_comm]
      rw [he]
      exact U.smul_mem _ hT
    | zero =>
      intro c
      rw [smul_zero, Matrix.map_zero _ (map_zero _)]
      exact U.zero_mem
    | add B C _ _ x y =>
      intro c
      rw [smul_add]
      convert U.add_mem (x c) (y c) using 1
      ext u v
      exact map_add f _ _
    | smul r B _ x =>
      intro c
      rw [smul_smul]
      exact x _
  have he : ((1:L) • A.map i).map f = A := by
    ext u v
    change f (1 * i (A u v)) = A u v
    rw [scale,hf,mul_one]
  exact he ▸ aux _ h 1

end MRScout
#print axioms MRScout.matrix_descend
