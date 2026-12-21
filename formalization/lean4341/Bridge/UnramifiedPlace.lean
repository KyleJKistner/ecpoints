import Bridge.UnramifiedRank

/-!
# Unramified rank at actual finite places

The absolute degree quotient works without coprimality between the
coefficient and residue characteristics. The same argument applies to
OAI's decomposition groups over number fields.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
namespace ECPoints.Local.Unramified
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Representation Function Module Filter
open Selmer ResidualRows Primitive Bar Boundary ContinuousFibre
open scoped Topology

section General

variable {q : ℕ} [Fact q.Prime] {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Finite V]

/-- Existence of an arithmetic lift and its degree data in OAI's notation. -/
theorem exists_absolute (q : ℕ) [Fact q.Prime] :
    ∃ F : GQp q, Nonempty (Degree (inertia q) F) := by
  obtain ⟨F,hF⟩ := absDegree_surjective q (Multiplicative.ofAdd 1)
  exact ⟨F,⟨⟨absDegree q,continuous_absDegree q,ker_absDegree q,hF⟩⟩⟩

/-- The local rank formula on the archive's `PlaceH1`. -/
theorem finrank_absolute {μ : Representation k (GQp q) V} (lc : IsLocallyConstant μ) :
    finrank k (classes μ (inertia q)) = finrank k μ.invariants := by
  obtain ⟨F,⟨D⟩⟩ := exists_absolute q
  exact finrank_classes D lc

/-- The same equality for OAI's finite places of a number field. -/
theorem finrank_numberField (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : qbar →+* Qpbar q) {μ : Representation k (localGal K ι) V}
    (lc : IsLocallyConstant μ) :
    finrank k (classes μ ((inertia q).subgroupOf (localGal K ι))) = finrank k μ.invariants := by
  obtain ⟨F,hF⟩ := localDegree_surjective K ι (Multiplicative.ofAdd 1)
  exact finrank_classes (F := F)
    ⟨localDegree K ι,continuous_localDegree K ι,ker_localDegree K ι,hF⟩ lc

end General

section Residual
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {μ : Representation (ZMod p) (GQp q) V}
local notation "k" => ZMod p

/-- The formulation using the Euler computation's actual boundary map. -/
theorem finrank_absolute_boundary (lc : IsLocallyConstant μ) :
    finrank k (classes μ (inertia q)) = finrank k (LinearMap.ker (Euler.boundary lc)) := by
  have h : LinearMap.ker (Euler.boundary lc) = μ.invariants := by
    ext v
    rw [Euler.ker_boundary,Representation.mem_invariants]
  rw [h,finrank_absolute lc]

theorem finite_ambient (lc : IsLocallyConstant μ) : Finite (PlaceH1 μ (𝓝)) := by
  let b : FieldBase p q (GQp q) := ⟨⟨MonoidHom.id _,.id⟩⟩
  have : Finite (placeCycles μ (𝓝)) := by
    rw [LocalCup.cycles_eq]
    exact Top.finiteZ b lc
  exact Finite.of_surjective _ (placeBoundaries μ (𝓝)).mkQ_surjective

/-- Lower bound under containment at the level of classes. -/
theorem lower (lc : IsLocallyConstant μ) (U : Submodule k (PlaceH1 μ (𝓝)))
    (contains : classes μ (inertia q) ≤ U) :
    finrank k μ.invariants ≤ finrank k U := by
  have := finite_ambient lc
  rw [← finrank_absolute lc]
  exact Submodule.finrank_mono contains

/-- A sufficient containment test for a positive local subcomplex.
It is enough to check its degree-one condition on unramified cocycles. -/
theorem lower_placeImage (lc : IsLocallyConstant μ) (P : Positive μ (𝓝))
    (admitCycles : ∀ a : placeCycles μ (𝓝), (∀ i ∈ inertia q, a.val i = 0) → a.val ∈ P.u1) :
    finrank k (LinearMap.ker (FibreSubgroup.principal μ)) ≤
      finrank k (placeImage μ (𝓝) P.u1) := by
  rw [ker_principal]
  apply lower lc
  intro x hx
  obtain ⟨a,h,e⟩ := (mem_classes _).mp hx
  exact ⟨a,admitCycles a h,e⟩

end Residual

#print axioms finrank_absolute
#print axioms finrank_numberField
#print axioms finrank_absolute_boundary
#print axioms finite_ambient
#print axioms lower
#print axioms lower_placeImage
end ECPoints.Local.Unramified
