import Bridge.Displacement
import OAI.NumberTheory.ShaAV.Statement.Points

/-!
# Point stability for a Galois extension of number fields

This is the deterministic step of the argument in stablepoints.tex.
It is valid for any SAV abelian variety and any Galois group admitting
no additive character with values in the old point group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ECPoints.Stability
open SAV Module Displacement
variable {k : Type} [Field k] (A : AbVar k)
  (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L]
  [Algebra K L] [IsScalarTower k K L]

abbrev up := A.map (IsScalarTower.toAlgHom k K L)

def action : Gal(L/K) →* AddMonoid.End (A.Point L) where
  toFun σ := A.map (σ.restrictScalars k).toAlgHom
  map_one' := AddMonoidHom.ext fun P => A.map_id P
  map_mul' σ τ := AddMonoidHom.ext fun P =>
    A.map_comp (σ.restrictScalars k).toAlgHom (τ.restrictScalars k).toAlgHom P

theorem fixes : Fixes (up A K L) (action A K L) := by
  intro σ x
  have h : (σ.restrictScalars k).toAlgHom.comp (IsScalarTower.toAlgHom k K L) =
      IsScalarTower.toAlgHom k K L := AlgHom.ext σ.commutes
  exact (A.map_comp (σ.restrictScalars k).toAlgHom _ x).symm.trans
    (congrArg (fun f => A.map f x) h)

theorem intermediate (h : Function.Surjective (up A K L)) (F : IntermediateField K L) :
    Function.Surjective (up A K F) := by
  intro y
  let j := F.val.restrictScalars k
  obtain ⟨x,hx⟩ := h (A.map j y)
  refine ⟨x,A.map_injective j ?_⟩
  exact (A.map_comp j (IsScalarTower.toAlgHom k K F) x).symm.trans hx

variable [IsGalois K L]

theorem descent (y : A.Point L) (h : ∀ σ, action A K L σ y = y) :
    y ∈ (up A K L).range :=
  spec_descent_of_fixed (X := A.sch) (IsScalarTower.toAlgHom k K L)
    (fun σ : Gal(L/K) => (σ.restrictScalars k).toAlgHom)
    (fun x => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x).mpr) y h

variable [Module.Finite ℤ (A.Point L)]
  (hr : finrank ℤ (A.Point K) = finrank ℤ (A.Point L))
  (hold : Old (up A K L))

include hr hold in
theorem quotient_embedding :
    ∃ j : (A.Point L ⧸ (up A K L).range) →+ (Additive Gal(L/K) →+ A.Point K),
      Function.Injective j :=
  ⟨obstruction _ _ (A.map_injective _) hr hold (fixes A K L),
    obstruction_injective _ _ _ hr hold (fixes A K L) (descent A K L)⟩

include hr hold in
theorem onto_of_no_characters (h : ∀ d : Additive Gal(L/K) →+ A.Point K, d = 0) :
    Function.Surjective (up A K L) :=
  onto _ _ (A.map_injective _) hr hold (fixes A K L) (descent A K L) h

theorem p_group_iff {p : ℕ} (hG : IsPGroup p Gal(L/K))
    (hM : ∀ x : A.Point K, p • x = 0 → x = 0) :
    Function.Surjective (up A K L) ↔
      finrank ℤ (A.Point K) = finrank ℤ (A.Point L) ∧ Old (up A K L) := by
  constructor
  · intro h
    let e := AddEquiv.ofBijective (up A K L) ⟨A.map_injective _,h⟩
    exact ⟨e.toIntLinearEquiv.finrank_eq,fun y _ => h y⟩
  · rintro ⟨r,t⟩
    exact onto_of_no_characters A K L r t (no_characters hG hM)

end ECPoints.Stability

#print axioms ECPoints.Stability.quotient_embedding
#print axioms ECPoints.Stability.p_group_iff
