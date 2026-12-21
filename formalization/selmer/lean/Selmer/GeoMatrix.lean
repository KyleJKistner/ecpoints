import Selmer.GeoFree
import Selmer.SwitchEvaluation

/-!
# Baseline matrices and finite specializations from one integral basis

The matrices are the columns of the action on the integral Tate module.
Reducing their coefficients gives the untwisted specialization for any
switch homomorphism. Its level comparison uses no further local input.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage
open KummerControl Matrix Normalize SwitchRing

variable {G R I T : Type*} [Group G] [CommRing R] [AddCommGroup T] [Module R T]
  [Fintype I] [DecidableEq I] (L : G →* Module.End R T) (e : (I → R) ≃ₗ[R] T)

def actionColumns (g : G) : Matrix I I R :=
  Matrix.of fun i j => e.symm (L g (e (Pi.single j 1))) i

theorem actionColumns_apply (g : G) (x : I → R) :
    actionColumns L e g *ᵥ x = e.symm (L g (e x)) := by
  have he : differential (actionColumns L e g) = e.symm.toLinearMap ∘ₗ L g ∘ₗ e.toLinearMap := by
    apply (Pi.basisFun R I).ext
    intro j
    rw [Pi.basisFun_apply]
    change actionColumns L e g *ᵥ Pi.single j 1 = _
    rw [Matrix.mulVec_single_one]
    rfl
  exact LinearMap.congr_fun he x

def matrices : G →* Matrix I I R where
  toFun := actionColumns L e
  map_one' := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [actionColumns_apply,Matrix.one_mulVec,map_one]
    exact e.symm_apply_apply _
  map_mul' g h := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec,actionColumns_apply,actionColumns_apply,actionColumns_apply,
      e.apply_symm_apply,map_mul]
    rfl

variable {S H : Type*} [CommRing S] [CommGroup H]
  (ρ : R →+* S) (onto : Function.Surjective ρ) {π : R} {m : ℕ}
  (ker : ∀ r, ρ r = 0 ↔ π ^ m ∣ r) (ν : G →* H)

def baseMatrices : G →* Matrix I I S :=
  ρ.mapMatrix.toMonoidHom.comp (matrices L e)

def baseLevel : Level π m L (specialized (baseMatrices L e ρ) ν 1) where
  ρ := ρ
  surj := onto
  p := (mapVector ρ).toAddMonoidHom.comp e.symm.toLinearMap.toAddMonoidHom
  onto x := by
    choose y hy using fun i => onto (x i)
    exact ⟨e y,show ρ ∘ e.symm (e y) = x by rw [e.symm_apply_apply]; exact funext hy⟩
  kernel x := by
    change ρ ∘ (e.symm x) = 0 ↔ _
    constructor
    · intro hx
      choose y hy using fun i => (ker _).mp (congrFun hx i)
      exact ⟨e y,by rw [← map_smul,show π ^ m • y = e.symm x from (funext hy).symm,
        e.apply_symm_apply]⟩
    · rintro ⟨y,rfl⟩
      rw [map_smul]
      exact funext fun i => (ker _).mpr ⟨e.symm y i,rfl⟩
  smul r x := by
    change ρ ∘ e.symm (r • x) = ρ r • (ρ ∘ e.symm x)
    rw [map_smul]
    exact funext fun i => map_mul ρ r (e.symm x i)
  act g x := by
    change ρ ∘ (e.symm (L g x)) = (1 : S) •
      ((actionColumns L e g).map ρ *ᵥ (ρ ∘ e.symm x))
    rw [one_smul]
    funext i
    rw [Function.comp_apply,← RingHom.map_mulVec,actionColumns_apply,e.apply_symm_apply]

end Selmer.KummerPreimage

#print axioms Selmer.KummerPreimage.matrices
#print axioms Selmer.KummerPreimage.baseLevel
