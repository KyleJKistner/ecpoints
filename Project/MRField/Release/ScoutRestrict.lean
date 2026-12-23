import MRField.Release.ScoutOnePrime

/-!
# Use the geometric Galois action, without de Rham coordinates

For a fixed prime, lifting a Lie map through the exponential and descending
it only requires its integer matrix to commute with torsion at that prime.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 1150
namespace MRScout.OnePrime
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open MRScout.Abelian MRScout.Fields MRScout.Periods
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.morphisms
local notation "ι" => Sp.pt (RingHom.id ℂ)

open Groups
variable {K : IntermediateField ℚ ℂ} [NumberField K] (A : SAV.AbVar K)
local notation "sK" => Sp.pt (algebraMap K ℂ)

/-- Restriction to the algebraic numbers also works for a nonsurjective
field endomorphism of the complex numbers. -/
theorem restrict (i : ℂ →+* ℂ) (hi : (sK).map i = sK) :
    ∃ g : GK K, ∀ x : AlgebraicClosure K, embedding K (absolute K g x) = i (embedding K x) := by
  let r := i.toRatAlgHom.restrictNormal' qbar
  have e (x : qbar) : (r x : ℂ) = i x := i.toRatAlgHom.restrictNormal_commutes qbar x
  have fix : i.comp (algebraMap K ℂ) = algebraMap K ℂ := by
    simpa only [Sp.toRingHom_map,Sp.toRingHom_pt] using congrArg Scheme.pt.toRingHom hi
  have hr : r ∈ GK K := (mem_GK K).mpr fun x hx =>
    Subtype.ext ((e x).trans (DFunLike.congr_fun fix ⟨x,hx⟩))
  let g : GK K := ⟨r,hr⟩
  refine ⟨g, fun x => ?_⟩
  change (identification K (transport K g x) : ℂ) = i (identification K x)
  rw [transport_apply]
  exact e _

theorem equiv (i : ℂ →+* ℂ) (hi : (sK).map i = sK) :
    ∃ g : GK K, ∀ {n : ℕ} (hn : 0 < n) (v w : (group A).lattice sK),
      A.act (absolute K g) (torsionMap A hn v) = torsionMap A hn w ↔
        (group A).map i hi (divide n v) = divide n w := by
  obtain ⟨g,hg⟩ := restrict i hi
  have fix : i.comp (algebraMap K ℂ) = algebraMap K ℂ := by
    simpa only [Sp.toRingHom_map, Sp.toRingHom_pt] using congrArg Scheme.pt.toRingHom hi
  let i' : ℂ →ₐ[K] ℂ := ⟨i, fun x => DFunLike.congr_fun fix x⟩
  have sq : (embedding K).comp (SAV.galHom K (absolute K g)) =
      i'.comp (embedding K) := AlgHom.ext hg
  refine ⟨g,?_⟩
  intro n hn v w
  change A.act _ (period A hn v) = period A hn w ↔ _
  rw [← (faithful A).eq_iff,SAV.AbVar.act, ← A.map_comp,sq,A.map_comp,
    realization,realization,← natural,(compare A ℂ).injective.eq_iff]

end MRScout.OnePrime
#print axioms MRScout.OnePrime.restrict
#print axioms MRScout.OnePrime.equiv
