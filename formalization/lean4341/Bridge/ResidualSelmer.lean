import Bridge.RationalPlaces
import Bridge.LocalLift
import Bridge.KummerQuotient
import Bridge.UnramifiedRecord
import Bridge.SelmerCount

/-!
# The residual Selmer subgroup in the two libraries

The archive’s H¹ and point conditions at all finite primes give
the all-places Selmer group of the associated abelian variety at
odd p, with no global duality or finiteness hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
namespace ECPoints.Curve
open SAV Function
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Primitive Bar FibreSubgroup
open scoped Topology ECPoints.Tate
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p

def residualSel : Submodule k (residualH1 E p) :=
  ⨅ s : Nat.Primes, (kummerSpace E p s).comap (restrictAt E p s)

theorem mem_residualSel (x : residualH1 E p) :
    x ∈ residualSel E p ↔ ∀ s, restrictAt E p s x ∈ kummerSpace E p s :=
  Submodule.mem_iInf _

theorem archive_local (x : residualH1 E p) :
    (variety E).res (savLift q) ((variety E).toWC ℚ p.val (archiveH1 E p x)) = 0 ↔
      restrictAt E p q x ∈ kummerSpace E p q := by
  obtain ⟨a,rfl⟩ := (boundaries (residual E p) (𝓝)).mkQ_surjective x
  rw [archiveH1_mk,AbVar.toWC_mk,restrictAt_mk,kummer_principal]
  exact sav_local_zero E p q a

theorem archive_selmer_iff (hp : 3 ≤ p.val) (x : residualH1 E p) :
    archiveH1 E p x ∈ (variety E).Sel ℚ p.val ↔ x ∈ residualSel E p := by
  have po := p.property.odd_of_ne_two (by omega)
  have he : p.val • (variety E).toWC ℚ p.val (archiveH1 E p x) = 0 := by
    rw [← map_nsmul,AbVar.smul_Hn,map_zero]
  rw [AbVar.mem_sel_iff,Bridge.sha_finite_places (variety E) savLift po _ he,mem_residualSel]
  exact forall_congr' fun q => archive_local E p q x

def archiveSelmer (hp : 3 ≤ p.val) : residualSel E p ≃+ (variety E).Sel ℚ p.val where
  toEquiv := (archiveH1 E p).toEquiv.subtypeEquiv
    (p := fun x => x ∈ residualSel E p) (q := fun x => x ∈ (variety E).Sel ℚ p.val)
    (fun x => (archive_selmer_iff E p hp x).symm)
  map_add' x y := Subtype.ext (map_add (archiveH1 E p) x.val y.val)

theorem residual_card (hp : 3 ≤ p.val) :
    Nat.card (residualSel E p) =
      Nat.card (FG.Q ((variety E).Point ℚ) p.val) *
      Nat.card (FG.mult ((variety E).Sha ℚ) p.val).ker :=
  (Nat.card_congr (archiveSelmer E p hp).toEquiv).trans
    (Count.kummer_card (variety E) ℚ p.property.pos)

end ECPoints.Curve

#print axioms ECPoints.Curve.archive_local
#print axioms ECPoints.Curve.archiveSelmer
#print axioms ECPoints.Curve.residual_card
