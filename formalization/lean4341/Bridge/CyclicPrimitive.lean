import Bridge.CyclicRelative
import Bridge.RelativePrimitive

/-!
# Stability from primitive tests on all cyclic quotients

Choose one primitive character for each proper cyclic quotient
kernel. A test at one torsion level for each chosen character gives
stability of the whole marked field. Characters, events, and levels
are tested on that original sample. No independence or comparison
with the distribution of the cyclic fields themselves is used.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace ECPoints.CyclicRank
open SAV Function ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical Fin.CommRing
open Filter Topology

variable {G : Type} [CommGroup G] [Finite G]
  (E : WeierstrassCurve ℚ) (p : Nat.Primes) (hG : IsPGroup p.val G)

abbrev Layer (k : ℕ) := Fin (p.val ^ (k+1))

abbrev Fibre (k : ℕ) : AddSubgroup (Layer p k) :=
  RelativeTwist.kernel (pow_succ p.val k)

lemma fibre_nonzero (k : ℕ) : Fibre p k ≠ ⊥ := by
  apply (AddSubgroup.nontrivial_iff_ne_bot _).mp
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [Fibre,RelativeTwist.card_kernel]
  exact p.property.one_lt

include hG in
theorem realize_fin (H : Kernel G) :
    ∃ (k : ℕ) (ℓ : G →* Multiplicative (Layer p k)),
      Surjective ℓ ∧ ℓ.ker = H.val := by
  obtain ⟨k,ℓ,hℓ,he⟩ := realize p hG H
  let e := AddEquiv.toMultiplicative (ZMod.finEquiv (p.val ^ (k+1))).symm.toAddEquiv
  refine ⟨k,e.toMonoidHom.comp ℓ,e.surjective.comp hℓ,?_⟩
  exact (MonoidHom.ker_comp_of_injective ℓ e.toMonoidHom e.injective).trans he

variable (φ : GQ →* G) (lc : IsLocallyConstant φ) (onto : Surjective φ)

def PrimitiveTest (k : ℕ) (ℓ : G →* Multiplicative (Layer p k)) : Prop :=
  Test (Fibre p k) E p (character φ ℓ)

variable [E.IsElliptic]

include hG lc onto in
theorem primitive_top
    (tests : ∀ (k : ℕ) (ℓ : G →* Multiplicative (Layer p k)),
      Surjective ℓ → PrimitiveTest E p φ k ℓ) :
    Stable (variety E) (Record.cut φ) := by
  apply (rank_iff_steps _ φ lc onto).mpr
  intro H
  obtain ⟨k,ℓ,hℓ,he⟩ := realize_fin p hG H
  exact relative_step (Fibre p k) E p φ lc onto ℓ hℓ H he
    (fibre_nonzero p k) (tests k ℓ hℓ)


variable {I U : Type*} (f : I → (GQ →* G))
  (hf : ∀ i, IsLocallyConstant (f i)) (ho : ∀ i, Surjective (f i))
  (S : U → Set I) {l : Filter U}
  (hS : ∀ᶠ u in l, (S u).Finite ∧ (S u).Nonempty)

include hf ho hS in
theorem primitive_transfer
    (tests : ∀ H : Kernel G, ∃ (k : ℕ) (ℓ : G →* Multiplicative (Layer p k)) (Q : I → Prop),
      Surjective ℓ ∧ ℓ.ker = H.val ∧
      (∀ i, Q i → PrimitiveTest E p (f i) k ℓ) ∧
      Tendsto (fun u => probability (S u) Q) l (𝓝 1)) :
    Tendsto (fun u => probability (S u)
      (fun i => Stable (variety E) (Record.cut (f i)))) l (𝓝 1) := by
  choose k ℓ Q sur ker hq ht using tests
  refine steps_tendsto (variety E) f hf ho S hS Q ?_ ht
  intro H i hi
  exact relative_step (Fibre p (k H)) E p (f i) (hf i) (ho i) (ℓ H) (sur H) H (ker H)
    (fibre_nonzero p (k H)) (hq H i hi)

include hG hf ho hS in
theorem primitive_tendsto
    (Q : ∀ k, (G →* Multiplicative (Layer p k)) → I → Prop)
    (hq : ∀ k (ℓ : G →* Multiplicative (Layer p k)), Surjective ℓ →
      ∀ i, Q k ℓ i → PrimitiveTest E p (f i) k ℓ)
    (tests : ∀ k (ℓ : G →* Multiplicative (Layer p k)), Surjective ℓ →
      Tendsto (fun u => probability (S u) (Q k ℓ)) l (𝓝 1)) :
    Tendsto (fun u => probability (S u)
      (fun i => Stable (variety E) (Record.cut (f i)))) l (𝓝 1) := by
  apply primitive_transfer E p f hf ho S hS
  intro H
  obtain ⟨k,ℓ,hℓ,e⟩ := realize_fin p hG H
  exact ⟨k,ℓ,Q k ℓ,hℓ,e,hq k ℓ hℓ,tests k ℓ hℓ⟩

include hG hf ho hS in
theorem finite_tendsto
    (tests : ∀ (k : ℕ) (ℓ : G →* Multiplicative (Layer p k)), Surjective ℓ →
      Tendsto (fun u => probability (S u)
        (fun i => Finite (RelativeTwist.sel (Fibre p k) E p (character (f i) ℓ)))) l (𝓝 1)) :
    Tendsto (fun u => probability (S u)
      (fun i => Stable (variety E) (Record.cut (f i)))) l (𝓝 1) :=
  primitive_tendsto E p hG f hf ho S hS
    (fun k ℓ i => Finite (RelativeTwist.sel (Fibre p k) E p (character (f i) ℓ)))
    (fun k _ _ _ => test_of_finite (Fibre p k) E p) tests

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.primitive_top
#print axioms ECPoints.CyclicRank.primitive_transfer
#print axioms ECPoints.CyclicRank.primitive_tendsto
#print axioms ECPoints.CyclicRank.finite_tendsto
