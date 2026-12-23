import MRField.Release.QAProbeNativeState
import MRField.Release.QAProbeSingleImage

/-! The permutation quotient of one normalized old box. Its state,
order bound and quietness use only the two actual vertices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400
namespace QAProbe.Native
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
namespace Design
variable [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]
    {D : Design F W} {u v : F.Vertex}

local instance finite_digits (W : Plan p l Λ) [Module.Finite (ZMod p) W.V]
    [Module.Finite (ZMod p) W.W] : Finite (Archive.Coordinates.Digits W) := by
  have : Finite W.V := Module.finite_of_finite (ZMod p)
  have : Finite W.W := Module.finite_of_finite (ZMod p)
  unfold Archive.Coordinates.Digits
  infer_instance

namespace Single
variable (d : D.Single u v)

abbrev Space (D : Design F W) (u v : F.Vertex) :=
  Set.range (D.digits u v)

def entry : Entry K where
  Y := Equiv.Perm (Space D u v)
  finite := Fintype.ofFinite _
  f := (permRep (D.digits u v) d.stable).comp (incl h)

theorem order : Nat.card d.entry.Y ≤ (Archive.precision W).factorial := by
  change Nat.card (Equiv.Perm (Space D u v)) ≤ _
  rw [Nat.card_perm]
  exact Nat.factorial_le ((Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq
    (Archive.Coordinates.digit_count (W := W)))

theorem continuous : IsLocallyConstant d.entry.f :=
  (perm_lc _ d.stable d.locally).comp_continuous
    (show Continuous (incl h) from continuous_subtype_val.subtype_mk _)

theorem quiet :
    Quiet d.entry.f (support F ![u,v]) := by
  intro q hq ρ g hg
  apply perm_fixed _ d.stable (incl h (resK K ρ g))
  intro a
  apply d.inertia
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
    D.reading u v (incl h g) = D.reading u v (incl h g') := by
  let a := Set.rangeFactorization (D.digits u v) 1
  have eq := congrArg (fun e : Equiv.Perm (Space D u v) => e a) he
  change permRep _ d.stable (incl h g) a = permRep _ d.stable (incl h g') a at eq
  unfold a at eq
  rw [perm_eval,perm_eval,mul_one,mul_one] at eq
  have eq' : D.digits u v (incl h g) = D.digits u v (incl h g') := congrArg Subtype.val eq
  exact congrArg (fun z => z.2.2) (congrFun eq' ⟨W.J,mem_powerset.mpr (Subset.refl _)⟩)

end Single
end Design
end QAProbe.Native
#print axioms QAProbe.Native.Design.Single.order
#print axioms QAProbe.Native.Design.Single.continuous
#print axioms QAProbe.Native.Design.Single.quiet
#print axioms QAProbe.Native.Design.Single.recover
