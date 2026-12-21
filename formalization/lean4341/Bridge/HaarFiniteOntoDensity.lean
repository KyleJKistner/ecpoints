import Bridge.HaarFiniteCharacters
import Bridge.PowerLocalMixture

/-!
# Negligible loss on imposing surjectivity

Uniformly sample the actual bounded characters. The exceptional mass is
at most the mass of wild/tame coordinates that fail the label-hitting
condition. The latter mass tends to zero in each of the finitely many
fibers. This works for all nontrivial abelian p-groups with p odd.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8200

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal
open Function Filter ECPoints.PowerLocal.Conditioning
open scoped Classical Topology

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {X : ℝ}

variable (G S) [Nontrivial G]

theorem notFull_prob :
    Tendsto (fun X : ℝ => prob (fun x : Sample G S X => ¬Full x)) atTop (𝓝 0) := by
  simpa only [prob,Nat.card_eq_fintype_card,sample_card] using failure_negligible G S

variable (p : Nat.Primes)

theorem notFull_coordinates (n : ℕ) :
    Tendsto (fun X : ℝ => prob (fun x : Coordinates p n G X => ¬Full x.2)) atTop
      (𝓝 0) :=
  Mixture.tendsto_prob_rescaled (T := Sample G {p}) (fun w : Choices p n G => (cost w : ℝ))
    cost_real_pos (fun _ x => ¬Full x) (notFull_prob G {p})

variable {G} (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

include hp in
omit [Nontrivial G] in
theorem nonsurjective_le (X : ℝ) :
    prob (fun f : Characters G X => ¬onto f) ≤
      prob (fun x : Coordinates p (level p hG) G X => ¬Full x.2) := by
  rw [← prob_equiv (allEquiv p hp hG X)]
  unfold prob
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  apply Nat.card_le_card_of_injective
    (fun x => ⟨x.val,fun h => x.property (combine_surjective x.val.1 x.val.2 h)⟩)
  intro x y e
  have ee := congrArg Subtype.val e
  exact Subtype.ext ee

include hp hG in
theorem nonsurjective_negligible :
    Tendsto (fun X : ℝ => prob (fun f : Characters G X => ¬onto f)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => prob_nonneg _) (nonsurjective_le p hp hG)
    (notFull_coordinates G p (level p hG))

include hp hG in
theorem transfer_events
    (P : ∀ X, Characters G X → Prop) (Q : ∀ X, ↥(MarkedSpace G X) → Prop)
    (hQ : ∀ X φ, Q X φ ↔ P X (removeMark p hp hG φ)) :
    Tendsto (fun X => prob (P X) - prob (Q X)) atTop (𝓝 0) := by
  let : ∀ X : ℝ, Fintype (Characters G X) :=
    fun X => Fintype.ofEquiv _ (allEquiv p hp hG X)
  exact tendsto_prob_sub_equiv (fun X (f : Characters G X) => onto f)
    (nonsurjective_negligible p hp hG) (markedEquiv p hp hG) P Q hQ

include hp hG in
theorem transfer_uniformProb (P : ℝ → (GQ →* G) → Prop) :
    Tendsto (fun X => prob (fun f : Characters G X => P X f.val) -
      uniformProb (MarkedSpace G X) (fun φ => P X φ.val)) atTop (𝓝 0) :=
  transfer_events p hp hG (fun X f => P X f.val) (fun X φ => P X φ.val.val)
    (fun _ _ => Iff.rfl)

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.nonsurjective_negligible
#print axioms ECPoints.Conductor.HaarFinite.Tame.transfer_uniformProb
