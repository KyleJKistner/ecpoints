import Bridge.Division
/-!
# Saturation of an inclusion of point groups

The quotient has no torsion exactly when every division of an old
point is old. Unlike rank equality, saturation descends to any
intermediate field even when rank has increased at the top.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace ECPoints
open SAV Stability Displacement

namespace Division

variable {M N V : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
  (f : M →+ N)

def Saturated : Prop :=
  ∀ y : N, ∀ n : ℤ, n ≠ 0 → n • y ∈ f.range → y ∈ f.range

theorem saturated_old (h : Saturated f) : Old f := by
  intro y hy
  obtain ⟨n,hn,e⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp hy
  exact h y n hn (e.symm ▸ f.range.zero_mem)

theorem saturated_onto [Module.Finite ℤ N] (h : Saturated f) (hi : Function.Injective f)
    (hr : Module.finrank ℤ M = Module.finrank ℤ N) : Function.Surjective f := by
  intro y
  obtain ⟨n,hn,e⟩ := multiple f hi hr y
  exact h y n hn e

theorem saturated_middle (g : N →+ V) (hi : Function.Injective g)
    (h : Saturated (g.comp f)) : Saturated f := by
  rintro y n hn ⟨x,hx⟩
  obtain ⟨z,hz⟩ := h (g y) n hn ⟨x,by rw [AddMonoidHom.comp_apply,hx,map_zsmul]⟩
  exact ⟨z,hi hz⟩

variable {k K L : Type} [Field k] (A : AbVar k)
  [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
  [IsScalarTower k K L]

theorem saturated_intermediate (h : Saturated (up A K L)) (B : IntermediateField K L) :
    Saturated (up A K B) := by
  let j := B.val.restrictScalars k
  apply saturated_middle _ (A.map j) (A.map_injective j)
  have he : (A.map j).comp (up A K B) = up A K L := by
    apply AddMonoidHom.ext
    intro x
    exact (A.map_comp j (IsScalarTower.toAlgHom k K B) x).symm
  rw [he]
  exact h

theorem division_exponent [IsGalois K L] {d : ℕ} (he : ∀ g : Gal(L/K), g^d = 1)
    (hold : Old (up A K L)) (P : A.Point L)
    (n : ℤ) (hn : n ≠ 0) (hy : n • P ∈ (up A K L).range) :
    d • P ∈ (up A K L).range := by
  apply descent
  intro g
  obtain ⟨x,hx⟩ := hy
  let T := action A K L g P - P
  have ht : IsOfFinAddOrder T := by
    apply isOfFinAddOrder_iff_zsmul_eq_zero.mpr
    refine ⟨n,hn,?_⟩
    unfold T
    rw [smul_sub, ← map_zsmul, ← hx, fixes A K L g x, sub_self]
  have hu : action A K L g T = T := by
    obtain ⟨z,hz⟩ := hold T ht
    rw [← hz]
    exact fixes A K L g z
  have hu' (m : ℕ) : action A K L (g^m) P = m • T + P := by
    induction m with
    | zero => rw [pow_zero,map_one,zero_smul,zero_add]; rfl
    | succ m ih =>
      rw [pow_succ',map_mul]
      change action A K L g (action A K L (g^m) P) = _
      rw [ih,map_add,map_nsmul,hu,add_smul,one_smul,add_assoc]
      exact congrArg _ (sub_add_cancel _ _).symm
  have e := hu' d
  rw [he,map_one] at e
  have hz : d • T = 0 := add_right_cancel (e.symm.trans (zero_add P).symm)
  unfold T at hz
  rw [smul_sub,sub_eq_zero] at hz
  rw [map_nsmul,hz]

end Division
end ECPoints
#print axioms ECPoints.Division.saturated_intermediate
#print axioms ECPoints.Division.division_exponent
