-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import MRField.Release.MRGeometry.Xu.DivisionGalois
import OAI.NumberTheory.Transcendence.MumfordTate.H.AJGeomEtView

/-! # The étale tower of the abelian variety cell -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Deep
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes

namespace MumfordTateAbelian

noncomputable section

variable {k : Type} [Field k] {g : ℕ}

/-- The underlying separated finite-type scheme of an abelian variety. -/
def scheme (A : AbelianScheme g (Sp k)) : SchFT k where
  X := A.scheme.left
  π := A.scheme.hom
  sft := {
    toIsSeparated := inferInstance
    toQuasiCompact := inferInstance
    toLocallyOfFiniteType := inferInstance }

/-- The complex of schemes consisting of the abelian variety in degree zero. -/
abbrev cell (A : AbelianScheme g (Sp k)) : Cell (SchFT k) := Cell.single (scheme A)

/-- The spectrum map of an automorphism of the algebraic closure, as an isomorphism. -/
def galoisSpectrumIso (σ : GQ) : Sp qbar ≅ Sp qbar where
  hom := Sp.map σ.toAlgHom.toRingHom
  inv := Sp.map (σ⁻¹).toAlgHom.toRingHom
  hom_inv_id := by
    rw [← Sp.map_comp, ← Sp.map_id]
    exact congrArg Sp.map (RingHom.ext σ.apply_symm_apply)
  inv_hom_id := by
    rw [← Sp.map_comp, ← Sp.map_id]
    exact congrArg Sp.map (RingHom.ext σ.symm_apply_apply)

variable (A : AbelianScheme g (Sp k)) (e : k →+* qbar) (p : ℕ) [Fact p.Prime]

/-- Identify the étale tower of a single geometric cell with the ordinary
étale tower of the underlying scheme. -/
def cellSchemeEtTower (i : ℤ) :
    (((cell A).bch (Sp.map e)).etTower p i).Hom (Et.tower (A.pullback (Sp.map e)).scheme.left p i) :=
  (Cell.singleEtTowerX (Cell.geomForget e) p i (scheme A)).comp
    ((cell A).mapEtTowerX (SFT.baseChangeFunctor (Sp.map e)) (SFT.forget _) p i)

/-- The scheme map presenting the framework transport is the base automorphism
of the geometric fiber. -/
theorem geomCart_eq_baseAutomorphismMap (σ : GQ) (h : ∀ a, σ (e a) = e a) :
    (Cell.geomCart σ h (scheme A)).hom =
      DivisionTorsor.baseAutomorphismMap A (Sp.map e) (galoisSpectrumIso σ) (Cell.geom_comp σ h) := by
  apply pullback.hom_ext
  · change (Cell.geomCart σ h (scheme A)).hom ≫ ((scheme A).cart (Sp.map e)).hom = _
    rw [Cell.geomCart_fac]
    exact (DivisionTorsor.baseAutomorphismMap_fst A (Sp.map e) (galoisSpectrumIso σ) (Cell.geom_comp σ h)).symm
  · change (Cell.geomCart σ h (scheme A)).hom ≫ ((scheme A).baseChange (Sp.map e)).π = _
    rw [SFT.Cart.over]
    exact (DivisionTorsor.baseAutomorphismMap_snd A (Sp.map e) (galoisSpectrumIso σ) (Cell.geom_comp σ h)).symm

/-- The comparison of towers carries the framework's geometric action to
pullback along the base automorphism of the abelian variety. -/
theorem cellSchemeEtTower_geomAlong (i : ℤ) (σ : GQ) (h : ∀ a, σ (e a) = e a) :
    (cellSchemeEtTower A e p i).comp (((cell A).geomAlong σ h).pullEtTower p i) =
      (Et.pullTower p i (DivisionTorsor.baseAutomorphismMap A (Sp.map e)
        (galoisSpectrumIso σ) (Cell.geom_comp σ h))).comp (cellSchemeEtTower A e p i) := by
  let a := Cell.singleEtTowerX (Cell.geomForget e) p i (scheme A)
  let b := (cell A).mapEtTowerX (SFT.baseChangeFunctor (Sp.map e)) (SFT.forget _) p i
  let c := Cell.geomCartNat σ h
  let d := (cell A).natEtTowerX p i c.toNat
  let u := ((cell A).cartAlong c).pullEtTower p i
  let v := Et.pullTower p i (Cell.geomCart σ h (scheme A)).hom
  have hu : b.comp u = d.comp b :=
    Cell.Along.mapEtTowerX_pullEtTower_cartAlong p i (cell A) c
  have hv : a.comp d = v.comp a :=
    Cell.singleEtTowerX_natEtTowerX (Cell.geomForget e) p i (scheme A) c.toNat
  have he : v.comp (a.comp b) =
      (Et.pullTower p i (DivisionTorsor.baseAutomorphismMap A (Sp.map e)
        (galoisSpectrumIso σ) (Cell.geom_comp σ h))).comp (cellSchemeEtTower A e p i) :=
    congrArg (fun f : (A.pullback (Sp.map e)).scheme.left ⟶ (A.pullback (Sp.map e)).scheme.left =>
      (Et.pullTower p i f).comp (cellSchemeEtTower A e p i)) (geomCart_eq_baseAutomorphismMap A e σ h)
  have hcalc : (a.comp b).comp u = v.comp (a.comp b) := by
    apply ATower.Hom.ext
    intro n x
    have e₁ := congrArg (fun f => f.f n x) hu
    have e₂ := congrArg (fun f => f.f n (b.f n x)) hv
    change b.f n (u.f n x) = d.f n (b.f n x) at e₁
    change a.f n (d.f n (b.f n x)) = v.f n (a.f n (b.f n x)) at e₂
    exact (congrArg (a.f n) e₁).trans e₂
  rw [Cell.geomAlong_eq]
  exact hcalc.trans he


/-- The comparison of towers is a bijection at each finite coefficient level. -/
theorem cellSchemeEtTower_bijective (i : ℤ) (n : ℕ) :
    Function.Bijective ((cellSchemeEtTower A e p i).f n) :=
  (Cell.singleEtTowerX_bijective (Cell.geomForget e) p i (scheme A) n).comp
    ((cell A).mapEtTowerX_bijective (SFT.baseChangeFunctor (Sp.map e)) (SFT.forget _) p i n)

/-- The same identification on rational étale cohomology. -/
def cellSchemeEtale (i : ℤ) :
    ((cell A).bch (Sp.map e)).ET p i ≃ₗ[ℚ_[p]] Et.cohomQ (A.pullback (Sp.map e)).scheme.left p i :=
  (cellSchemeEtTower A e p i).ratEquiv (cellSchemeEtTower_bijective A e p i)

/-- The identification in rational étale cohomology respects Galois pullback. -/
theorem cellSchemeEtale_geomAlong (i : ℤ) (σ : GQ) (h : ∀ a, σ (e a) = e a)
    (x : ((cell A).bch (Sp.map e)).ET p i) :
    cellSchemeEtale A e p i (((cell A).geomAlong σ h).pullET p i x) =
      Et.pullQ p i (DivisionTorsor.baseAutomorphismMap A (Sp.map e)
        (galoisSpectrumIso σ) (Cell.geom_comp σ h)) (cellSchemeEtale A e p i x) := by
  have e := congrArg ATower.Hom.rat (cellSchemeEtTower_geomAlong A e p i σ h)
  simp only [ATower.Hom.comp_rat] at e
  exact DFunLike.congr_fun e x

end
end MumfordTateAbelian
