import MRField.Release.MRGeometry.BaseComplex
import MRField.Release.MRGeometry.BaseDepth
import MRField.Cost
import OAI.NumberTheory.Transcendence.Arith.CFT.BaseChange

/-! # Two choices of algebraic closure give the same conductor

The comparison of the global Hecke characters is an application of
Match.pull. The local calculation applies to every finite place. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7300
namespace MRGeometry.Base
open MRField OAI.NumberTheory.Transcendence Groups MRScout.Fields
open OAI.NumberTheory.Transcendence.Arith CFT NumberField
open scoped Classical
attribute [local instance] MRScout.Fields.alg

def chooseEquiv (k : Type) [Field k] [NumberField k] : k ≃+* Arch.number k :=
  RingEquiv.ofBijective (chosen k) ⟨(chosen k).injective,chosen_onto k⟩

section
variable (K : IntermediateField ℚ ℂ) [NumberField K]

def turn : GQ := ((identification K).symm.restrictScalars ℚ).trans (Arch.iso K)

theorem lifted : GalLift (turn K) (chooseEquiv K).toRingHom := by
  intro x
  change Arch.iso K (algebraMap K (AlgebraicClosure K) x) =
    Arch.iso K ((identification K).symm (algebraMap K qbar x))
  rw [AlgEquiv.commutes]

theorem align (g : GK (Arch.number K)) :
    (Arch.group K).symm g = absolute K ((lifted K).pull g) := by
  ext x
  apply (identification K).injective
  change identification K ((Arch.iso K).symm (g.val (Arch.iso K x))) =
    identification K (MRScout.Fields.transport K ((lifted K).pull g) x)
  rw [MRScout.Fields.transport_apply]
  change _ = identification K ((Arch.iso K).symm
    (g.val (Arch.iso K ((identification K).symm (identification K x)))))
  rw [AlgEquiv.symm_apply_apply]

end

variable {k : Type} [Field k] [NumberField k] (χ : Character k)
local notation "K" => Arch.number k

theorem mark_pull : Arch.marks K (read k χ) =
    (Arch.marks k χ).comp (lifted K).pull (lifted K).pull.continuous := by
  refine CFT.Char.ext fun g => ?_
  change read k χ ((Arch.group K).symm g) = Arch.marks k χ ((lifted K).pull g)
  rw [align,read_mark]

theorem idele_pull :
    Arch.idele K (read k χ) = (Arch.idele k χ).baseChange (chooseEquiv K).toRingHom := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  change (Arch.marks K (read k χ)).hecke =
    (Arch.marks k χ).hecke.baseChange (chooseEquiv K).toRingHom
  rw [mark_pull]
  exact (match_iff ..).mp ((Arch.marks k χ).match_hecke.pull (lifted K))

@[simp] theorem cost : (read k χ).cost = χ.cost := by
  rw [Character.cost,Character.cost,idele_pull,same_size]

@[simp] theorem mem (d X : ℕ) :
    read k χ ∈ marks K d X ↔ χ ∈ marks k d X := by
  change orderOf (read k χ) = d ∧ (read k χ).cost ≤ X ↔ _
  rw [cost,show orderOf (read k χ) = orderOf χ from pull_order (back k) χ]
  rfl

end MRGeometry.Base
#print axioms MRGeometry.Base.align
#print axioms MRGeometry.Base.idele_pull
#print axioms MRGeometry.Base.cost
#print axioms MRGeometry.Base.mem
