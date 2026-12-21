import Bridge.CyclicPrimitive
import Bridge.RelativeCertificate

/-!
# Primitive determinants on the marked sample

A presentation of the correct primitive dual at one precision with
nonzero determinant gives a relative rank test. Precision, matrix
size and even the model may vary by sample. The tests at different
cyclic characters need not be independent.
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

open ECPoints.PrimePowerSwitch

variable {G : Type} [CommGroup G] (E : WeierstrassCurve ℚ) (p : Nat.Primes)
  (φ : GQ →* G) (k : ℕ) (ℓ : G →* Multiplicative (Layer p k))

def Certified : Prop :=
  ∃ (K : Coef.Model p.val (p.val ^ (k+1))) (m d : ℕ)
    (Y : Matrix (Fin d) (Fin d) (K.C.R m)),
    RelativeTwist.Presents E p k (character φ ℓ) K m Y ∧ 0 < m ∧ Y.det ≠ 0

theorem of_bounded (K : Coef.Model p.val (p.val ^ (k+1))) {r : ℕ}
    (h : RelativeTwist.Bounded E p k (character φ ℓ) K r) :
    PrimitiveTest E p φ k ℓ :=
  test_of_bound (Fibre p k) E p (pow_pos p.property.pos r)
    (RelativeTwist.additive_bound E p k (character φ ℓ) K h)

theorem of_certified (h : Certified E p φ k ℓ) : PrimitiveTest E p φ k ℓ := by
  obtain ⟨K,m,d,Y,hY,hm,hd⟩ := h
  exact of_bounded E p φ k ℓ K
    (RelativeTwist.det_nonzero E p k (character φ ℓ) K Y hY hm hd)

variable [Finite G] (hG : IsPGroup p.val G) [E.IsElliptic]

include hG in
theorem certified_top (lc : IsLocallyConstant φ) (onto : Surjective φ)
    (tests : ∀ (a : ℕ) (χ : G →* Multiplicative (Layer p a)),
      Surjective χ → Certified E p φ a χ) :
    Stable (variety E) (Record.cut φ) :=
  primitive_top E p hG φ lc onto (fun a χ hχ => of_certified E p φ a χ (tests a χ hχ))

include hG in
theorem certified_tendsto {I U : Type*} (f : I → (GQ →* G))
    (hf : ∀ i, IsLocallyConstant (f i)) (ho : ∀ i, Surjective (f i))
    (S : U → Set I) {l : Filter U}
    (hS : ∀ᶠ u in l, (S u).Finite ∧ (S u).Nonempty)
    (tests : ∀ (a : ℕ) (χ : G →* Multiplicative (Layer p a)), Surjective χ →
      Tendsto (fun u => probability (S u) (fun i => Certified E p (f i) a χ)) l (𝓝 1)) :
    Tendsto (fun u => probability (S u)
      (fun i => Stable (variety E) (Record.cut (f i)))) l (𝓝 1) :=
  primitive_tendsto E p hG f hf ho S hS
    (fun a χ i => Certified E p (f i) a χ)
    (fun a χ _ i => of_certified E p (f i) a χ) tests

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.certified_top
#print axioms ECPoints.CyclicRank.certified_tendsto
