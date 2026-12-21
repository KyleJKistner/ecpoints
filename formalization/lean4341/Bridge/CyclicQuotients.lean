import Bridge.CyclicPointRank

/-!
# Exact tests on proper cyclic quotient fields

These tests use the original marking. In a finite abelian p-group
one needs only maps onto cyclic groups of order p^(k+1). The trivial
quotient contributes no condition.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace ECPoints.CyclicRank
open SAV Function ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical
variable {G : Type} [CommGroup G] [Finite G]
  (A : AbVar ℚ) (φ : GQ →* G) (lc : IsLocallyConstant φ) (onto : Surjective φ)

def Stable (F : IntermediateField ℚ QB) : Prop :=
  Module.rank ℤ (A.Point F) = Module.rank ℤ (A.Point ℚ)

lemma stable_bot : Stable A ⊥ := by
  let e := IntermediateField.botEquiv ℚ QB
  exact le_antisymm
    (LinearMap.rank_le_of_injective (A.map e.toAlgHom).toIntLinearMap (A.map_injective _))
    (LinearMap.rank_le_of_injective (A.map e.symm.toAlgHom).toIntLinearMap (A.map_injective _))

lemma stable_subfield {F K : IntermediateField ℚ QB} (h : F ≤ K) (hK : Stable A K) :
    Stable A F := by
  have h₁ : Module.rank ℤ (A.Point F) ≤ Module.rank ℤ (A.Point K) :=
    LinearMap.rank_le_of_injective (A.map (IntermediateField.inclusion h)).toIntLinearMap
      (A.map_injective _)
  have h₂ : Module.rank ℤ (A.Point ℚ) ≤ Module.rank ℤ (A.Point F) :=
    LinearMap.rank_le_of_injective (Stability.up A ℚ F).toIntLinearMap (A.map_injective _)
  exact le_antisymm (h₁.trans hK.le) h₂

omit [Finite G] in
lemma stable_trivial : Stable A (subfield φ ⊤) := by
  rw [subfield,Subgroup.comap_top,
    ← IntermediateField.fixingSubgroup_bot,InfiniteGalois.fixedField_fixingSubgroup]
  exact stable_bot A

omit [Finite G] in
lemma cut_quotient {D : Type} [Group D] (ℓ : G →* D) :
    Record.cut (ℓ.comp φ) = subfield φ ℓ.ker :=
  congrArg IntermediateField.fixedField (MonoidHom.comap_ker ℓ φ).symm

abbrev Kernel (G : Type) [CommGroup G] := {H : Subgroup G // H ≠ ⊤ ∧ IsCyclic (G ⧸ H)}

variable (p : Nat.Primes) (hG : IsPGroup p.val G)

include hG in
theorem realize (H : Kernel G) :
    ∃ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))),
      Surjective ℓ ∧ ℓ.ker = H.val := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (hG.to_quotient H.val)
  cases k with
  | zero =>
    rw [pow_zero,← Subgroup.index_eq_card,Subgroup.index_eq_one] at hk
    exact (H.property.1 hk).elim
  | succ k =>
    let := H.property.2
    let e : (G ⧸ H.val) ≃* Multiplicative (ZMod (p.val ^ (k+1))) :=
      mulEquivOfCyclicCardEq (by rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod];exact hk)
    refine ⟨k,e.toMonoidHom.comp (QuotientGroup.mk' H.val),
      e.surjective.comp (QuotientGroup.mk'_surjective _),?_⟩
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective,QuotientGroup.ker_mk']

variable [Module.Finite ℤ (A.Point (Record.cut φ))]

include lc onto in
theorem top_iff : Stable A (Record.cut φ) ↔ ∀ H : Kernel G, Stable A (subfield φ H.val) := by
  refine ⟨fun h H => stable_subfield A (subfield_le φ H.val) h,fun h => ?_⟩
  apply top_rank A φ lc onto
  intro H hc
  by_cases htop : H = ⊤
  · subst H
    exact stable_trivial A φ
  · exact h ⟨H,htop,hc⟩

include lc onto hG in
theorem all_orders :
    Stable A (Record.cut φ) ↔
      ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))), Surjective ℓ →
        Stable A (Record.cut (ℓ.comp φ)) := by
  constructor
  · intro h _ ℓ _
    rw [cut_quotient]
    exact stable_subfield A (subfield_le _ _) h
  · intro h
    refine (top_iff A φ lc onto).mpr (fun H => ?_)
    obtain ⟨k,ℓ,hℓ,e⟩ := realize p hG H
    have he := h k ℓ hℓ
    rwa [cut_quotient,e] at he

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.realize
#print axioms ECPoints.CyclicRank.top_iff
#print axioms ECPoints.CyclicRank.all_orders
