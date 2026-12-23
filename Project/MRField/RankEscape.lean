import MRField.HighResidual
import MRField.PrecisionChoice

/-!
# Failure of the length bound forces escape at every fixed lifting depth
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}



open SAV

theorem Uniform.Dense.weaken {Ω : Type} [Finite Ω] {P Q : Ω → Prop}
    (m : Uniform.Dense ε P) (h : ∀ w, P w → Q w) : Uniform.Dense ε Q := by
  have hi : Function.Injective (fun w : {w // P w} => (⟨w.val,h _ w.prop⟩ : {w // Q w})) :=
    fun _ _ e => Subtype.ext (by have hh := congrArg Subtype.val e; exact hh)
  exact lt_of_lt_of_le m (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ hi))

namespace Series
variable (V : AbVar k) {t : ℕ} {s' : Setup h (p^(m+1))}
    {c' : Atom (Arch.number k) (p^(m+1)) → A}
    (T : Series s' c' (atLayer V p t (m+1)) a b J ε)

def escape :=
  ∀ l r : ℕ, ∀ᶠ d in atTop, Uniform.Dense (ε/2)
    (fun z => (T.trial d).event z ∧
      r < Change.depthRank V p t (m+1) l ((T.trial d).character z))

theorem escape_of_many (H : T.manyLengths (Change.obstacles V p t (m+1))) : T.escape V := by
  intro l r
  filter_upwards [H (l+r)] with d hd
  let e := T.trial d
  let _ (t : e.T) : Fintype (e.Slot t) := @Fintype.ofFinite _ (e.options t).2
  apply hd.weaken
  rintro z ⟨hz,hc⟩
  refine ⟨hz,?_⟩
  exact Nat.lt_of_add_lt_add_left (hc.trans_le (Change.depth_bound V _ _ _))

end Series
end Sampling
end MRField
#print axioms MRField.Sampling.Series.escape_of_many
