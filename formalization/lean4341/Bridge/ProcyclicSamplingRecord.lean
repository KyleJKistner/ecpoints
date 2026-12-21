import Bridge.ProcyclicSamplingCount

/-!
# The simultaneous recording quotient over an abelian base field

We retain the attained pair (linear action, relative abelian character).
This need not be the direct product of the two images. Evaluation of
independent classes gives the full Cartesian product with the tuple space.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {A B ι : Type*} [CommGroup A] [CommGroup B] (χ : GQ →* A)
local notation "L" => residual E p
local notation "V" => Leaf p


variable (z : ι → Cycle E p) (ψ : χ.ker →* B)

abbrev retained := (restricted E p χ).prod ψ
abbrev record := ((Record.π E p χ z).comp χ.ker.subtype).prod ψ
abbrev Recorded := (record E p χ z ψ).range
abbrev qmap := (record E p χ z ψ).rangeRestrict

theorem qmap_onto : Function.Surjective (qmap E p χ z ψ) :=
  (record E p χ z ψ).rangeRestrict_surjective

def pack (g : Recorded E p χ z ψ) :
    (retained E p χ ψ).range × (ι → V) :=
  (⟨((base E p χ z g.val.1).val.1,g.val.2), by
    obtain ⟨u,rfl⟩ := qmap_onto E p χ z ψ g
    exact ⟨u,rfl⟩⟩,tuple E p χ z g.val.1)

theorem pack_qmap (u : χ.ker) :
    pack E p χ z ψ (qmap E p χ z ψ u) =
      ((retained E p χ ψ).rangeRestrict u,values E p z u.val) := rfl

theorem pack_injective : Function.Injective (pack E p χ z ψ) := by
  intro g h e
  obtain ⟨u,rfl⟩ := qmap_onto E p χ z ψ g
  obtain ⟨v,rfl⟩ := qmap_onto E p χ z ψ h
  rw [pack_qmap,pack_qmap] at e
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
  have ht : retained E p χ ψ u = retained E p χ ψ v := congrArg Subtype.val h₁
  have ht₁ := congrArg Prod.fst ht
  have ht₂ := congrArg Prod.snd ht
  refine Subtype.ext (Prod.ext ((Record.eq_iff E p χ z u.val v.val).mpr ⟨?_,h₂⟩)
    ht₂)
  exact Prod.ext ht₁
    ((MonoidHom.mem_ker.mp u.property).trans (MonoidHom.mem_ker.mp v.property).symm)

variable [Fintype ι] (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hz : LinearIndependent (ZMod p) (classes E p z))

include hp hi hz in
theorem pack_surjective : Function.Surjective (pack E p χ z ψ) := by
  rintro ⟨⟨_,u,rfl⟩,y⟩
  obtain ⟨v,hρ,hψ,hv⟩ := fibre_values E p χ hp hi z hz ψ u y
  exact ⟨qmap E p χ z ψ v,Prod.ext (Subtype.ext (Prod.ext (Units.ext hρ) hψ)) hv⟩

include hp hi hz in
theorem recorded_card :
    Nat.card (Recorded E p χ z ψ) =
      Nat.card (retained E p χ ψ).range * p.val ^ (2 * Fintype.card ι) := by
  let e := Equiv.ofBijective (pack E p χ z ψ)
    ⟨pack_injective E p χ z ψ,pack_surjective E p χ z ψ hp hi hz⟩
  rw [Nat.card_congr e,Nat.card_prod,tuple_card]


def pairProjection (g : (retained E p χ ψ).range) :
    (restricted E p χ).range × ψ.range :=
  (⟨g.val.1, by obtain ⟨_,u,rfl⟩ := g; exact ⟨u,rfl⟩⟩,
    ⟨g.val.2, by obtain ⟨_,u,rfl⟩ := g; exact ⟨u,rfl⟩⟩)

theorem pairProjection_injective : Function.Injective (pairProjection E p χ ψ) := by
  intro g h e
  have h₁ := congrArg Subtype.val (congrArg Prod.fst e)
  have h₂ := congrArg Subtype.val (congrArg Prod.snd e)
  exact Subtype.ext (Prod.ext h₁ h₂)

variable [Finite ψ.range]

omit [Fintype ι] in
theorem retained_finite : Finite (retained E p χ ψ).range := by
  let _ := units_finite p
  exact Finite.of_injective _ (pairProjection_injective E p χ ψ)

theorem recorded_finite : Finite (Recorded E p χ z ψ) := by
  let _ := retained_finite E p χ ψ
  exact Finite.of_injective _ (pack_injective E p χ z ψ)

theorem recorded_le :
    Nat.card (Recorded E p χ z ψ) ≤
      Nat.card (restricted E p χ).range * Nat.card ψ.range * p.val ^ (2 * Fintype.card ι) := by
  let _ := units_finite p
  let _ := retained_finite E p χ ψ
  rw [← tuple_card]
  have h := Nat.card_le_card_of_injective _ (pairProjection_injective E p χ ψ)
  have h' := Nat.card_le_card_of_injective _ (pack_injective E p χ z ψ)
  rw [Nat.card_prod] at h h'
  exact h'.trans (Nat.mul_le_mul_right _ h)

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.pack_injective
#print axioms ECPoints.Curve.Sampling.pack_surjective
#print axioms ECPoints.Curve.Sampling.recorded_card
#print axioms ECPoints.Curve.Sampling.recorded_finite
#print axioms ECPoints.Curve.Sampling.recorded_le
