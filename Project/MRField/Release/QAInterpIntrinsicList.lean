import MRField.Release.QAInterpResidualLift
import MRField.Release.QACornerAllowed

/-! A first-level bound at the chosen lattice. The auxiliary locations
are only used to prove existence of a list for the fixed tests. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace QAInterp.LatticeDigits
open MRField MRChecks.Power
open scoped Classical
variable {R U M G : Type} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup M] [Group G] [TopologicalSpace G] {π : R}
    {D : AddMonoid.End M} (q : QACorner.Readings π U D)
    (α : DiscreteAction G M) (ρ : G →* Module.End R U)
    (tests : Submodule R (G → U)) (I : Set G)
    {W : Type} {H : W → Type} (τ : ∀ i, H i → G)
    (d : ∀ i, QACorner.LocalRule D (H i)) (comm : α.stable D)
    {l n : ℕ} (σ : Fin l → G)

local notation "A" => QACorner.LocalRule.allowed α τ d
local notation "μ" => QACorner.LocalRule.parameter α τ d comm

theorem allowed_list [Finite (level μ 1)] (bd : Nat.card (level μ 1) ≤ 2^n) :
    ∃ f : Fin n → G, ∀ z ∈ A, (∀ g, D (z g) = 0) → (∀ j, z (f j) = 0) → z = 0 := by
  let read : level μ 1 →+ (G → M) := (A).subtype.comp (level μ 1).subtype
  have fin : Finite read.range := Finite.of_surjective _ read.rangeRestrict_surjective
  have card := Nat.card_le_card_of_surjective _ read.rangeRestrict_surjective
  obtain ⟨f,hf⟩ := QAInterp.select n read.range (card.trans bd)
  refine ⟨f,fun z hz hk => hf z ⟨⟨⟨z,hz⟩,?_⟩,rfl⟩⟩
  rw [level.mem,pow_one]
  exact Subtype.ext (funext hk)

theorem intrinsic_list (agree : ∀ g u, q.value 1 (ρ g u) = α.act g (q.value 1 u))
    (sat' : sat π tests ≤ tests)
    (cont : ∀ x ∈ tests, IsLocallyConstant (q.value 1 ∘ x))
    (pass : ∀ x ∈ tests, α.crossed (q.value 1 ∘ x) → (∀ g ∈ I, q.value 1 (x g) = 0) →
      (∀ i, q.value 1 (x (σ i)) = 0) → q.value 1 ∘ x ∈ A)
    [Finite (level μ 1)] (bd : Nat.card (level μ 1) ≤ 2^n) :
    ∃ f : Fin (l+n) → G, Detects π ρ tests I f := by
  obtain ⟨f,hf⟩ := allowed_list α τ d comm bd
  refine ⟨Fin.append σ f,fun z hz vanish => ?_⟩
  obtain ⟨x,hx,rfl,hc,hi⟩ := lift_first q α ρ tests I agree sat' cont hz
  have aux (i : Fin l) : q.value 1 (x (σ i)) = 0 := by
    apply (reduce_zero q _).mp
    simpa using vanish (Fin.castAdd n i)
  have h := pass x hx hc hi aux
  have eq : q.value 1 ∘ x = 0 := by
    apply hf _ h
    · intro g
      simpa only [Function.comp_apply,pow_one] using q.killed 1 (x g)
    intro i
    apply (reduce_zero q (x := x) _).mp
    simpa using vanish (Fin.natAdd l i)
  exact funext fun g => (reduce_zero q g).mpr (congrFun eq g)

end QAInterp.LatticeDigits
#print axioms QAInterp.LatticeDigits.allowed_list
#print axioms QAInterp.LatticeDigits.intrinsic_list
