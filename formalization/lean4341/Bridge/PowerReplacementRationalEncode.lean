import Bridge.PowerReplacementRationalPosition

/-!
# Counting affine subgroups by compressed point labels

For a nontrivial Sylow, it is enough that an affine lift of one nonidentity
element fixing x must fix y whenever x and y have the same label. Trivial
Sylows give the common kernel for every point.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology

namespace Affine
open Subgroup MulAction

variable {G Y : Type*} [Group G] [Group Y] [Finite Y]
    (p : Nat.Primes) (f : G →* Y) (X : Type*) [MulAction G X]
    (hY : Nat.card Y ∣ p.val * (p.val^2 - 1)) (h : Transport f X)

include hY h in
theorem block_same (s : Sylow p.val Y) (x y : X) (b : Y)
    (hb : b ∈ (s : Subgroup Y)) (ne : b ≠ 1)
    (same : ∀ a, f a = b → a • x = x → a • y = y) :
    block p f X (s,x) = block p f X (s,y) := by
  obtain ⟨a,rfl,ha⟩ := h.fibre b x x
  have hn : a ∉ common f X := fun hc => ne ((common_iff f X a).mp hc).1
  have hu : a ∈ block p f X (s,x) := ⟨hb,ha⟩
  have hv : a ∈ block p f X (s,y) := ⟨hb,same a rfl ha⟩
  exact le_antisymm (unique_le p f X h hY hn hu hv) (unique_le p f X h hY hn hv hu)

omit [Finite Y] in
include h in
theorem block_trivial (s : Sylow p.val Y) (x : X)
    (h₀ : ∀ b ∈ (s : Subgroup Y), b = 1) : block p f X (s,x) = common f X := by
  refine le_antisymm ?_ (common_le p f X _)
  intro g hg
  have he := h₀ _ hg.1
  exact (common_iff f X g).mpr ⟨he,h.point g he x hg.2⟩

include hY h in
theorem encoded_count (Z : Type*) [Finite Z] [Nonempty Z]
    (encode : ∀ b : Y, b ^ p.val = 1 → b ≠ 1 → ∃ τ : X → Z,
      ∀ x y, τ x = τ y → ∀ a, f a = b → a • x = x → a • y = y) :
    Nat.card (Positions p f X) ≤ (p.val+1) * Nat.card Z := by
  have each (s : Sylow p.val Y) : ∃ τ : X → Z, ∀ x y,
      τ x = τ y → block p f X (s,x) = block p f X (s,y) := by
    by_cases hn : ∃ b ∈ (s : Subgroup Y), b ≠ 1
    · obtain ⟨b,hb,ne⟩ := hn
      obtain ⟨τ,hτ⟩ := encode b (sylow_pow p hY s hb) ne
      exact ⟨τ,fun x y he => block_same p f X hY h s x y b hb ne (hτ x y he)⟩
    · push Not at hn
      exact ⟨fun _ => Classical.arbitrary _,fun x y _ =>
        (block_trivial p f X h s x hn).trans (block_trivial p f X h s y hn).symm⟩
  choose τ hτ using each
  let pos (i : Positions p f X) := i.property.choose
  let code (i : Positions p f X) := ((pos i).1,τ (pos i).1 (pos i).2)
  have inj : Function.Injective code := by
    intro i j he
    apply Subtype.ext
    rw [← i.property.choose_spec,← j.property.choose_spec]
    change block p f X (pos i) = block p f X (pos j)
    change ((pos i).1,τ (pos i).1 (pos i).2) = ((pos j).1,τ (pos j).1 (pos j).2) at he
    generalize pos i = a, pos j = b at he ⊢
    rcases a with ⟨s,x⟩
    rcases b with ⟨t,y⟩
    obtain ⟨rfl,eq⟩ := Prod.mk.inj he
    exact hτ s x y eq
  apply (Nat.card_le_card_of_injective code inj).trans
  rw [Nat.card_prod]
  exact Nat.mul_le_mul_right _ (sylow_count p hY)

end Affine
end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.Affine.block_same
#print axioms ECPoints.Exclusion.PrimeIdeals.Affine.block_trivial
#print axioms ECPoints.Exclusion.PrimeIdeals.Affine.encoded_count
