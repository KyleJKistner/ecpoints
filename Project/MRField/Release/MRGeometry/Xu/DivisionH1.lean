-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import MRField.Release.MRGeometry.Xu.AnalyticDivision
import MRField.Release.MRGeometry.Xu.DivisionGeometry
import MRField.Release.MRGeometry.Xu.DivisionTorsor
import MRField.Release.MRGeometry.Xu.EtaleRestriction

/-! # The finite-level comparison between étale cohomology and torsion -/

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes

namespace MumfordTateAbelian.DivisionTorsor

noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable {g : ℕ} (A : AbelianScheme g (Sp k))
variable (q : ℕ) [Fact q.Prime] (m : ℕ) [NeZero (q ^ m)]

attribute [local implicit_reducible] Sh.const

/-- The finite étale multiplication cover is a torsor under its rational torsion points. -/
def constantDivisionTorsor : ConstantTorsor (divisionProjection A (q ^ m))
    (G := rationalTorsion A q m) where
  translation := divisionTranslation A q m
  over_translation _ _ _ := rfl
  translation_add := divisionTranslation_add A q m
  difference := divisionDifferenceMorphism A q m
  difference_translation := divisionDifference_translation A q m
  translation_difference p x := divisionTranslation_difference A q m p (x.val 0) (x.val 1)

omit [Fact q.Prime] [IsAlgClosed k] in
private lemma divisionCover_constant {M : Type*}
    (u : (divisionCover A (q ^ m)).Hom (Sh.const (EtSite A.scheme.left) M))
    (p : A.scheme.left.GeomPt) (x : divisionCover A (q ^ m) p)
    (r : A.scheme.left.GeomPt) (y : divisionCover A (q ^ m) r) : u p x = u r y := by
  let : ConnectedSpace A.scheme.left := GeometricallyConnected.connectedSpace_of_subsingleton A.scheme.hom
  exact ConstantSections.value_eq (divisionChart A (q ^ m)) u p r x y

omit [Fact q.Prime] [IsAlgClosed k] in
private lemma divisionCover_nonempty : ∃ p : A.scheme.left.GeomPt, Nonempty (divisionCover A (q ^ m) p) := by
  let : ConnectedSpace A.scheme.left := GeometricallyConnected.connectedSpace_of_subsingleton A.scheme.hom
  let p := OverPoint.ofPoint (Classical.choice (inferInstance : Nonempty A.scheme.left))
  obtain ⟨t, _⟩ := divisionProjection_surjective A (q ^ m) p ()
  exact ⟨p, ⟨t⟩⟩

variable (s : k →+* ℂ) [ArtinKit]

set_option maxHeartbeats 1200000 in
include s in
/-- The torsor pushout realizes characters of the multiplication kernel as
étale cohomology in degree one. -/
def divisionTorsorH1 :
    (rationalTorsion A q m →ₗ[ZMod (q ^ m)] ZMod (q ^ m)) ≃ₗ[ZMod (q ^ m)]
      Et.cohom (ZMod (q ^ m)) A.scheme.left 1 := by
  let R := ZMod (q ^ m)
  let T := constantDivisionTorsor A q m
  let ha := divisionProjection_surjective A (q ^ m)
  let f := T.classOfCharacter (M := R) ha
  have hconst := divisionCover_constant A q m (M := R)
  have hz (z : (AbSh.const (EtSite A.scheme.left) R).H 1) :
      (AbSh.const (EtSite A.scheme.left) R).resH (Sh.cech.aug (divisionProjection A (q ^ m)) 0) 1 z = 0 := by
    have e := chartRestriction_eq_zero_of_pull_eq_zero R (divisionMap A (q ^ m)) 1
      (divisionProjection A (q ^ m)) z
      (division_pull_etale_zero A s (q ^ m) (etaleAbEquiv R A.scheme.left 1 z))
    change (AbSh.const (EtSite A.scheme.left) R).resH
      ((divisionProjection A (q ^ m)).comp (Sh.cech.pr (divisionProjection A (q ^ m)) 0)) 1 z = 0
    rw [AbSh.resH_comp, AddMonoidHom.comp_apply, e, map_zero]
  have hf : Function.Bijective f := by
    obtain ⟨p, ⟨x⟩⟩ := divisionCover_nonempty A q m
    exact ⟨T.classOfCharacter_injective hconst p x ha, fun z =>
      (T.classOfCharacter_exact hconst p x ha z).mp (hz z)⟩
  let e : (rationalTorsion A q m →ₗ[R] R) ≃+ Et.cohom R A.scheme.left 1 :=
    (AddMonoidHom.toZModLinearMapEquiv (q ^ m)).symm.trans
      ((AddEquiv.ofBijective f hf).trans (etaleAbEquiv R A.scheme.left 1))
  exact { e with map_smul' := ZMod.map_smul e }

/-- The comparison sends a character to the étale class of the associated division torsor. -/
@[simp] theorem divisionTorsorH1_apply (χ : rationalTorsion A q m →ₗ[ZMod (q ^ m)] ZMod (q ^ m)) :
    divisionTorsorH1 A q m s χ =
      etaleAbEquiv (ZMod (q ^ m)) A.scheme.left 1
        ((constantDivisionTorsor A q m).classOfCharacter
          (divisionProjection_surjective A (q ^ m)) χ.toAddMonoidHom) := rfl

end
end MumfordTateAbelian.DivisionTorsor
