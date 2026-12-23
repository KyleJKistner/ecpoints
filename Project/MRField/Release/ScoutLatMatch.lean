import MRField.Release.ScoutLatGraphMap
import MRField.Release.ScoutLatTransport
import MRField.Release.ScoutLatRestrict
import MRField.Release.ScoutLoss
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Match the two coordinate systems by the size of the first kernels

No Galois action is involved in this choice of coordinates. The auxiliary
matching can be prescribed arbitrarily on the first parameter kernels.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5500
namespace MRScout.Lattice
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G]
  {ρ σ : DiscreteAction G M} {α β : DiscreteAction G N} {γ : DiscreteAction G W}
  {L : Scale D E l} {R : Scale D E t} {P : Family D Z} {s : G → Z → Z}
open Graph
variable {p a m : ℕ}

theorem Primary.exhausts (h : Ramified ρ D p m) : Exhausts (Primary.operator p D) := by
  intro x
  obtain ⟨n,hn⟩ := AddCommGroup.mem_primaryComponent.mp x.property
  exact ⟨m*n,(Primary.killed p).mpr ((Loss.exact_power h n x.val).mpr hn)⟩

theorem kernel_exponent (hd : poly p a D = 0) (x : D.ker) : p • x = 0 := by
  have hp : p • x.val ∈ (⊥ : AddSubgroup M) :=
    Graph.step (D := D) (fun y hy => by
      rw [AddSubgroup.mem_bot] at hy ⊢;rw [hy,map_zero]) hd
      (AddSubgroup.mem_bot.mpr x.property)
  exact Subtype.ext (AddSubgroup.mem_bot.mp hp)

variable [hp : Fact p.Prime]

theorem card_formula [Module (ZMod p) M] [Finite M] :
    Nat.card M = p ^ Module.finrank (ZMod p) M := by
  have h := @Module.natCard_eq_pow_finrank (ZMod p) M inferInstance inferInstance
    (inferInstance : Module (ZMod p) M) (Module.Finite.of_finite (R := ZMod p) (M := M))
  rw [Nat.card_zmod] at h
  exact h

theorem size_elementary [Finite M] (hm : ∀ x : M, p • x = 0) :
    ∃ n : ℕ, Nat.card M = p^n := by
  let im : Module (ZMod p) M := AddCommGroup.zmodModule hm
  refine ⟨Module.finrank (ZMod p) M,?_⟩
  exact card_formula

theorem elem_iso {K : Type} [Field K] [Module K M] [Module K N]
    [Finite M] [Finite N] (d : Module.finrank K M = Module.finrank K N) :
    Nonempty (M ≃+ N) := by
  obtain ⟨u⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq d
  exact ⟨u.toAddEquiv⟩

theorem elementary [Finite M] [Finite N] (hm : ∀ x : M, p • x = 0)
    (hn : ∀ y : N, p • y = 0) (eq : Nat.card M = Nat.card N) : Nonempty (M ≃+ N) := by
  let im : Module (ZMod p) M := AddCommGroup.zmodModule hm
  let in₀ : Module (ZMod p) N := AddCommGroup.zmodModule hn
  have d : Module.finrank (ZMod p) M = Module.finrank (ZMod p) N := by
    apply Nat.pow_right_injective hp.out.one_lt
    exact (card_formula (p := p) (M := M)).symm.trans
      (eq.trans (card_formula (p := p) (M := N)))
  exact elem_iso (K := ZMod p) d

theorem match_kernels (hd : poly p a D = 0) (he : poly p a E = 0)
    (sd : Surjective D) (se : Surjective E) (ex : Exhausts D) (ey : Exhausts E)
    [Finite D.ker] [Finite E.ker] (eq : Nat.card D.ker = Nat.card E.ker) :
    Nonempty (Coordinates D E) := by
  obtain ⟨i⟩ := elementary (kernel_exponent hd) (kernel_exponent he) eq
  obtain ⟨u,h,_⟩ := Graph.lift hd he sd se ex ey i
  exact ⟨⟨u,h⟩⟩

theorem match_quotient (hd : poly p a D = 0) (sd : Surjective D) (ex : Exhausts D)
    (fin : ∀ r, Finite (level D r)) (I : Index D l) : Nonempty (Coordinates D I.operator) := by
  have : Finite D.ker := by rw [← level.one];exact fin _
  have : Finite I.operator.ker := by rw [← level.one];exact I.scale.finite sd (fin _)
  refine match_kernels hd (I.scale.descends hd) sd (I.scale.onto_param sd) ex (ex.descend I.scale) ?_
  rw [← level.one,← level.one]
  exact (I.size sd (fin _) 1).symm

end MRScout.Lattice
#print axioms MRScout.Lattice.Primary.exhausts
#print axioms MRScout.Lattice.elementary
#print axioms MRScout.Lattice.match_kernels
#print axioms MRScout.Lattice.match_quotient
