import Bridge.CyclicSAV

/-!
# Passing from relative rank equalities to a finite abelian field

For each nontrivial cyclic quotient it suffices to descend the
rank to any strictly smaller subfield of that cyclic field. Every
such subfield is cyclic, and a maximal failing kernel would contradict
the corresponding descent. This works in each individual sample.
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

variable {G : Type} [CommGroup G] [Finite G]
  (A : AbVar ℚ) (φ : GQ →* G) (lc : IsLocallyConstant φ) (onto : Surjective φ)

omit [Finite G] in
lemma cyclic_above {H J : Subgroup G} (hc : IsCyclic (G ⧸ H)) (h : H ≤ J) :
    IsCyclic (G ⧸ J) := by
  apply isCyclic_of_surjective (QuotientGroup.map H J (MonoidHom.id G) h)
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective J x
  exact ⟨QuotientGroup.mk' H g,rfl⟩

def Step (H : Kernel G) : Prop :=
  ∃ J : Subgroup G, H.val < J ∧
    Module.rank ℤ (A.Point (subfield φ H.val)) = Module.rank ℤ (A.Point (subfield φ J))

theorem cyclic_descent (h : ∀ H : Kernel G, Step A φ H)
    (H : Subgroup G) (hc : IsCyclic (G ⧸ H)) :
    Stable A (subfield φ H) := by
  by_contra bad
  let S := {L : Subgroup G | IsCyclic (G ⧸ L) ∧ ¬Stable A (subfield φ L)}
  obtain ⟨L,⟨hL,hn⟩,maxL⟩ := (Set.toFinite S).exists_maximal ⟨H,hc,bad⟩
  have proper : L ≠ ⊤ := by
    intro he
    apply hn
    rw [he]
    exact stable_trivial A φ
  obtain ⟨J,hJ,hr⟩ := h ⟨L,proper,hL⟩
  exact hJ.not_ge (maxL ⟨cyclic_above hL hJ.le,fun hh => hn (hr.trans hh)⟩ hJ.le)

include lc onto in
theorem rank_iff_steps :
    Stable A (Record.cut φ) ↔ ∀ H : Kernel G, Step A φ H := by
  let := point_fg A φ lc
  refine ⟨fun h H => ?_,fun h => top_rank A φ lc onto (cyclic_descent A φ h)⟩
  exact ⟨⊤,lt_top_iff_ne_top.mpr H.property.1,
    (stable_subfield A (subfield_le φ H.val) h).trans (stable_trivial A φ).symm⟩

theorem steps_tendsto {I U : Type*} (f : I → (GQ →* G))
    (hf : ∀ i, IsLocallyConstant (f i)) (ho : ∀ i, Surjective (f i))
    (S : U → Set I) {l : Filter U}
    (hS : ∀ᶠ u in l, (S u).Finite ∧ (S u).Nonempty)
    (Q : Kernel G → I → Prop) (hq : ∀ H i, Q H i → Step A (f i) H)
    (tests : ∀ H, Tendsto (fun u => probability (S u) (Q H)) l (𝓝 1)) :
    Tendsto (fun u => probability (S u) (fun i => Stable A (Record.cut (f i)))) l (𝓝 1) :=
  transfer S hS _ Q (fun i hits => (rank_iff_steps A (f i) (hf i) (ho i)).mpr
    (fun H => hq H i (hits H))) tests

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.rank_iff_steps
#print axioms ECPoints.CyclicRank.steps_tendsto
