import Bridge.CyclicQuotients
import Bridge.Frequency

/-!
# The top-rank probability in a marked sample

Every test below uses the same sample and denominator. There is
one exceptional event for each distinct proper kernel giving a
cyclic quotient. No independence between these events is needed,
and no conductor distribution of a quotient is substituted.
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

variable {I T : Type*}

/-- This has the same expression as the uniform probability in the
target statement. -/
def probability (S : Set I) (P : I → Prop) : ℝ :=
  (Nat.card {x : S | P x.1} : ℝ) / (Nat.card S : ℝ)

lemma complement {S : Set I} (hS : S.Finite) (hne : S.Nonempty) (P : I → Prop) :
    probability S (fun i => ¬P i) = 1 - probability S P := by
  let : Fintype S := hS.fintype
  have h : 0 < (Fintype.card S : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne.to_subtype)
  unfold probability
  simp only [Nat.card_eq_fintype_card]
  have hle : Fintype.card {x : S | P x.1} ≤ Fintype.card S :=
    Fintype.card_subtype_le _
  have hcomp : Fintype.card {x : S | ¬ P x.1} = Fintype.card S - Fintype.card {x : S | P x.1} :=
    Fintype.card_subtype_compl (fun x : S => P x.1)
  rw [hcomp,Nat.cast_sub hle,sub_div,
    div_self h.ne']

theorem failure_bound [Fintype T] {S : Set I} (hS : S.Finite) (hne : S.Nonempty)
    (P : I → Prop) (Q : T → I → Prop) (h : ∀ i, (∀ t, Q t i) → P i) :
    0 ≤ 1 - probability S P ∧
      1 - probability S P ≤ ∑ t, (1 - probability S (Q t)) := by
  let : Finite S := hS.to_subtype
  simp_rw [← complement hS hne]
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let A := {x : S // ¬P x.val}
  let B := fun t : T => {x : S // ¬Q t x.val}
  have hex : ∀ x : A, ∃ t : T, ¬ Q t x.val.val := fun x =>
    not_forall.mp (fun ha => x.property (h _ ha))
  choose f hf using hex
  let g : A → Σ t, B t := fun x => ⟨f x,⟨x.val,hf x⟩⟩
  have hinj : Injective g := fun _ _ e =>
    Subtype.ext (congrArg (fun z : Σ t, B t => z.2.val) e)
  have hcard := Nat.card_le_card_of_injective g hinj
  rw [Nat.card_sigma] at hcard
  change (Nat.card A : ℝ) / (Nat.card S : ℝ) ≤ ∑ t, (Nat.card (B t) : ℝ) / (Nat.card S : ℝ)
  rw [← Finset.sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)

theorem transfer [Finite T] {U : Type*} (S : U → Set I) {l : Filter U}
    (hS : ∀ᶠ u in l, (S u).Finite ∧ (S u).Nonempty)
    (P : I → Prop) (Q : T → I → Prop) (h : ∀ i, (∀ t, Q t i) → P i)
    (tests : ∀ t, Tendsto (fun u => probability (S u) (Q t)) l (𝓝 1)) :
    Tendsto (fun u => probability (S u) P) l (𝓝 1) := by
  let := Fintype.ofFinite T
  have hlim : Tendsto (fun u => ∑ t : T, (1 - probability (S u) (Q t))) l (𝓝 0) := by
    simpa using tendsto_finsetSum (a := fun _ : T => (1:ℝ)-1) Finset.univ
      (fun t _ => (tests t).const_sub 1)
  have hzero : Tendsto (fun u => 1 - probability (S u) P) l (𝓝 0) :=
    squeeze_zero' (hS.mono fun _ hS => (failure_bound hS.1 hS.2 P Q h).1)
      (hS.mono fun _ hS => (failure_bound hS.1 hS.2 P Q h).2) hlim
  simpa using hzero.const_sub 1

variable {G : Type} [CommGroup G] [Finite G] (A : AbVar ℚ)
  (φ : I → (GQ →* G)) (lc : ∀ i, IsLocallyConstant (φ i)) (onto : ∀ i, Surjective (φ i))
  (fg : ∀ i, Module.Finite ℤ (A.Point (Record.cut (φ i))))

include lc onto fg in
theorem top_tendsto {U : Type*} (S : U → Set I) {l : Filter U}
    (hS : ∀ᶠ u in l, (S u).Finite ∧ (S u).Nonempty)
    (tests : ∀ H : Kernel G,
      Tendsto (fun u => probability (S u) (fun i => Stable A (subfield (φ i) H.val))) l (𝓝 1)) :
    Tendsto (fun u => probability (S u) (fun i => Stable A (Record.cut (φ i)))) l (𝓝 1) := by
  apply transfer S hS _ (fun (H : Kernel G) i => Stable A (subfield (φ i) H.val)) _ tests
  intro i
  let := fg i
  exact (top_iff A (φ i) (lc i) (onto i)).mpr

include lc onto fg in
theorem pgroup_tendsto (p : Nat.Primes) (hG : IsPGroup p.val G)
    {U : Type*} (S : U → Set I) {l : Filter U}
    (hS : ∀ᶠ u in l, (S u).Finite ∧ (S u).Nonempty)
    (tests : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))), Surjective ℓ →
      Tendsto (fun u => probability (S u) (fun i => Stable A (Record.cut (ℓ.comp (φ i))))) l (𝓝 1)) :
    Tendsto (fun u => probability (S u) (fun i => Stable A (Record.cut (φ i)))) l (𝓝 1) := by
  apply top_tendsto A φ lc onto fg S hS
  intro H
  obtain ⟨k,ℓ,hℓ,e⟩ := realize p hG H
  have he := tests k ℓ hℓ
  simp only [cut_quotient,e] at he
  exact he

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.failure_bound
#print axioms ECPoints.CyclicRank.pgroup_tendsto
