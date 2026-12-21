import Bridge.PrimeFixedDiagram
import Selmer.RowsPlaces

/-!
# Changing the positive complex in a short old chart

A cocycle in a short positive complex has zero differential. Hence it
suffices to know its local class in a second complex. This transfers
the old constants and their full span, allowing a principal coboundary.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
namespace ECPoints.Global.Prime.Excision.History
open Selmer Boundary ContinuousFibre Primitive ResidualRows
open Selmer.Bar Filter
open ConstantPositive

variable {k R W V : Type*} [Field k] [CommRing R]
  [AddCommGroup W] [Module k W] [AddCommGroup V] [Module R V]
  {G : Type*} [Group G] {N : G → Filter G}
  {L : G →* Module.End k W} {H : G →* Module.End R V}

def withPrincipal (H : G →* Module.End R V) (U : Submodule R (G → V)) :=
  U ⊔ LinearMap.range (FibreSubgroup.principal H)

theorem extend_le (i : W →+ V) (P Q : Positive L N)
    (compat : (∀ g x, i (L g x) = H g (i x)) ∨ P = Positive.silent L N)
    (short : P.u2 = ⊥)
    (match₁ : ∀ z : placeCycles L N, z.val ∈ localImage P → z.val ∈ localImage Q) :
    extend R (i.compLeft G) P.u1 ≤ withPrincipal H (extend R (i.compLeft G) Q.u1) := by
  rcases compat with act|silent
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    have dz : d1 L z.val = 0 := (Submodule.mem_bot k).mp (short ▸ P.mid z.val z.property)
    have hz : z.val ∈ localImage Q :=
      match₁ ⟨z.val,P.lc1 z.val z.property,dz⟩ (Submodule.mem_sup_left z.property)
    obtain ⟨y,hy,_,⟨w,rfl⟩,e⟩ := Submodule.mem_sup.mp hz
    refine Submodule.mem_sup.mpr ⟨i.compLeft G y,?_,_,⟨i w,rfl⟩,?_⟩
    · exact Submodule.subset_span ⟨⟨y,hy⟩,rfl⟩
    funext g
    change i (y g) + (H g (i w) - i w) = i (z.val g)
    rw [← act,← map_sub,← map_add]
    exact congrArg i (congrFun e g)
  subst P
  simpa only [Positive.silent,Constants.extend_bot] using
    (bot_le : (⊥ : Submodule R (G → V)) ≤ withPrincipal H (extend R (i.compLeft G) Q.u1))

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.extend_le
