import MRField.Release.QAProbeSingle

/-! The permutation quotient of a single old box, with the same
square-free precision budget as the joint archive. The size and
exceptional primes do not depend on other boxes in the menu. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400
namespace QAProbe
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains MRChecks.Primitive
open Inflation Panel Catalogue
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)

open IntermediateField MRField.Sites MRField.Euler
namespace ReadingPlan
variable [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]
    [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]
    {P : ReadingPlan A m t W} {u v : F.Vertex}

local instance finite_digits (W : Plan p l Λ) [Module.Finite (ZMod p) W.V]
    [Module.Finite (ZMod p) W.W] : Finite (Archive.Coordinates.Digits W) := by
  have : Finite W.V := Module.finite_of_finite (ZMod p)
  have : Finite W.W := Module.finite_of_finite (ZMod p)
  unfold Archive.Coordinates.Digits
  infer_instance

namespace Single
variable (d : P.Single F u v)

abbrev Space (P : ReadingPlan A m t W) (F : r.Panel e.event) (u v : F.Vertex) :=
  Set.range (P.digits F u v)

def entry : Entry K where
  Y := Equiv.Perm (Space P F u v)
  finite := Fintype.ofFinite _
  f := (permRep (P.digits F u v) d.stable).comp (incl h)

theorem order : Nat.card d.entry.Y ≤ (Archive.precision W).factorial := by
  change Nat.card (Equiv.Perm (Space P F u v)) ≤ _
  rw [Nat.card_perm]
  exact Nat.factorial_le ((Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq
    (Archive.Coordinates.digit_count (W := W)))

theorem continuous : IsLocallyConstant d.entry.f :=
  (perm_lc _ d.stable d.locally).comp_continuous
    (show Continuous (incl h) from continuous_subtype_val.subtype_mk _)

theorem quiet (hs : badPlaces A p ⊆ s.S) :
    Quiet d.entry.f (support F ![u,v]) := by
  intro q hq ρ g hg
  apply perm_fixed _ d.stable (incl h (resK K ρ g))
  intro a
  apply d.inertia hs
  refine conjugate _ ?_ a
  have out : ¬ QAProbe.allowed F ![u,v] (finPlace (Arch.number k) ρ) := by
    intro hw
    have e : (finPlace (Arch.number k) ρ).resPrime = q :=
      Subtype.ext (resPrime_finPlace (Arch.number k) ρ)
    exact hq (e ▸ under F ![u,v] hw)
  have mem : g.val ∈ localGal (Arch.number k) ρ :=
    (mem_localGal _ _).mpr (GK_antitone h ((mem_localGal K ρ).mp g.prop))
  exact ⟨q,ρ,out,⟨_,mem⟩,hg,rfl⟩

theorem recover {g g' : GK K} (he : d.entry.f g = d.entry.f g') :
    P.reading F u v (incl h g) = P.reading F u v (incl h g') := by
  let a := Set.rangeFactorization (P.digits F u v) 1
  have eq := congrArg (fun e : Equiv.Perm (Space P F u v) => e a) he
  change permRep _ d.stable (incl h g) a = permRep _ d.stable (incl h g') a at eq
  unfold a at eq
  rw [perm_eval,perm_eval,mul_one,mul_one] at eq
  have eq' : P.digits F u v (incl h g) = P.digits F u v (incl h g') := congrArg Subtype.val eq
  exact congrArg (fun z => z.2.2) (congrFun eq' ⟨W.J,mem_powerset.mpr (Subset.refl _)⟩)

end Single
end ReadingPlan
end QAProbe
#print axioms QAProbe.ReadingPlan.Single.order
#print axioms QAProbe.ReadingPlan.Single.continuous
#print axioms QAProbe.ReadingPlan.Single.quiet
#print axioms QAProbe.ReadingPlan.Single.recover
