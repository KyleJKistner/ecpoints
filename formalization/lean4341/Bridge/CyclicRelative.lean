import Bridge.CyclicLayers
import Bridge.RelativeStability

/-!
# One finite relative Selmer test per proper cyclic quotient

Relative tuples may use any nonzero subgroup of a finite additive
target. The finite test only inspects one torsion layer. Both the
exponent and the layer may depend on the sample and on the quotient.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace ECPoints.CyclicRank
open SAV Function ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical
open Filter Topology

open Selmer.Primitive
variable {G : Type} [CommGroup G] {D : Type} [AddCommGroup D]
  (B : AddSubgroup D) [Fintype B] (E : WeierstrassCurve ℚ) (p : Nat.Primes)

def Test (χ : Additive GQ →+ D) : Prop :=
  ∃ k n : ℕ, 0 < k ∧ k * Fintype.card B < p.val ^ n ∧
    ∀ z : RelativeTwist.sel B E p χ, p.val ^ n • z = 0 → k • z = 0

theorem test_of_bound {χ : Additive GQ →+ D} {k : ℕ} (hk : 0 < k)
    (kill : ∀ z : RelativeTwist.sel B E p χ, k • z = 0) : Test B E p χ := by
  let n := k * Fintype.card B
  have hlt : n < p.val ^ n :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left p.property.two_le _)
  exact ⟨k,n,hk,hlt,fun z _ => kill z⟩

theorem test_of_finite {χ : Additive GQ →+ D}
    (h : Finite (RelativeTwist.sel B E p χ)) : Test B E p χ :=
  test_of_bound B E p (Nat.card_pos (α := RelativeTwist.sel B E p χ))
    (fun _ => card_nsmul_eq_zero')

variable (φ : GQ →* G) (lc : IsLocallyConstant φ) (onto : Surjective φ)

include lc in
lemma subfield_fixing (J : Subgroup G) :
    (subfield φ J).fixingSubgroup = J.comap φ := by
  let q := QuotientGroup.mk' J
  have hf : IsLocallyConstant (q.comp φ) := lc.comp q
  have h := Record.cut_fixing _ hf
  rw [cut_quotient,← MonoidHom.comap_ker,show q.ker = J from QuotientGroup.ker_mk' J] at h
  exact h

variable (ℓ : G →* Multiplicative D) (sur : Surjective ℓ)

abbrev character := MonoidHom.toAdditiveLeft (ℓ.comp φ)

include lc in
lemma character_lc : LC₁ (𝓝) (fun g => character φ ℓ (.ofMul g)) :=
  (IsLocallyConstant.iff_eventually_eq _).mp (lc.comp fun g => (ℓ g).toAdd)

include onto sur in
lemma character_surjective : Surjective (character φ ℓ) := by
  intro d
  obtain ⟨a,ha⟩ := sur (Multiplicative.ofAdd d)
  obtain ⟨g,rfl⟩ := onto a
  exact ⟨.ofMul g,congrArg Multiplicative.toAdd ha⟩

omit [Fintype B] in
include sur in
lemma kernel_lt (hb : B ≠ ⊥) : ℓ.ker < (AddSubgroup.toSubgroup B).comap ℓ := by
  rw [← MonoidHom.comap_bot,Subgroup.comap_lt_comap_of_surjective sur,
    ← AddSubgroup.toSubgroup.map_bot,AddSubgroup.toSubgroup.lt_iff_lt]
  exact bot_lt_iff_ne_bot.mpr hb


variable [Finite D] [E.IsElliptic]

include lc onto sur in
theorem relative_step (H : Kernel G) (he : ℓ.ker = H.val)
    (hb : B ≠ ⊥) (ht : Test B E p (character φ ℓ)) :
    Step (variety E) φ H := by
  rcases H with ⟨H,hH⟩
  change ℓ.ker = H at he
  subst H
  let J := (AddSubgroup.toSubgroup B).comap ℓ
  let χ := character φ ℓ
  have htop : ∀ g : GQ, g ∈ (subfield φ ℓ.ker).fixingSubgroup ↔ χ (.ofMul g) = 0 := by
    intro g
    rw [subfield_fixing φ lc]
    rfl
  have hold : ∀ g : GQ, g ∈ (subfield φ J).fixingSubgroup ↔ χ (.ofMul g) ∈ B := by
    intro g
    rw [subfield_fixing φ lc]
    rfl
  have hf : IsLocallyConstant (ℓ.comp φ) := lc.comp ℓ
  have : FiniteDimensional ℚ (subfield φ ℓ.ker) := by
    rw [← cut_quotient]
    exact (Record.cut_galois _ hf).1
  let := NumberField.of_module_finite ℚ (subfield φ ℓ.ker)
  obtain ⟨k,n,hk,hlt,kill⟩ := ht
  refine ⟨J,?_,?_⟩
  · exact kernel_lt B ℓ sur hb
  · exact RelativeTwist.rank_of_level B E p χ (subfield φ J) (subfield φ ℓ.ker)
      htop hold (character_lc φ lc ℓ) (character_surjective φ onto ℓ sur) hk hlt kill

end ECPoints.CyclicRank
#print axioms ECPoints.CyclicRank.relative_step
