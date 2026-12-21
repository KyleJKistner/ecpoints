import Bridge.PrimeHistorySource

/-!
# The chosen primitive depends only on the old global tuple

Different positive complexes, local fillers or labels of distinguished
places give the same choice as soon as the old action and the old
lifted global cocycles coincide. This concerns the actual deterministic
choice in OldContinuous, not every possible cup primitive.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.History
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}

open Selmer.Bar Selmer.Frobenius
open ECPoints.Global.NorthBridge
open ECPoints.Global.Prime.Excision.Marked Marked.FieldModel

open Selmer.ContinuousFibre
section Choice
variable {R V Γ d : Type*} [CommRing R] [StarRing R] [AddCommGroup V] [Module R V]
  {f : Translation.Form R V} [Group Γ] {N : Γ → Filter Γ}

theorem cycles_ext {c c' : Cycles f d N} (hL : c.L = c'.L)
    (hχ : c.χ = c'.χ) (hx : c.x = c'.x) : c = c' := by
  cases c
  cases c'
  cases hL
  cases hχ
  cases hx
  rfl

theorem common_choice {c c' : Cycles f d N} (he : c = c')
    {S S' : Type*} {A : Places S Γ N} {A' : Places S' Γ N}
    (F : ∀ v, c.Fibre (A.loc v)) (G : ∀ v, c'.Fibre (A'.loc v))
    (hf : c.PositiveExact F) (hg : c'.PositiveExact G)
    (i : InjectiveH₂ A c.χ) (j : InjectiveH₂ A' c'.χ) :
    c.cochain F hf i = c'.cochain G hg j := by
  subst c'
  rfl

end Choice

variable {s t : Set Nat.Primes} (M : Marks s) {p : Nat.Primes} (hp : p ∈ s) (odd : 2 < p.val)
  {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {μ : GKS (supQ s) →* Module.End R V}
  (C : Diagram (sites point M) μ (𝓝) (fun _ => 𝓝))
  [Algebra (ZMod p) R] {χ : GKS (supQ s) →* R}
  (cyclo : ∀ g, χ g = algebraMap (ZMod p) R (character hp g))
  [StarRing R] {f : Translation.Form R V}
  [FiniteDimensional (ZMod p) R] (D : OldContinuous.Data C f χ)
  {ι : Type*} (x : OldContinuous.Columns C ι)
  (U : Finset s) (M' : Marks s) {ν : GKS (supQ s) →* Module.End R V}
  (C' : Diagram (sites point M') ν (𝓝) (fun _ => 𝓝))
  {χ' : GKS (supQ s) →* R} (cyclo' : ∀ g, χ' g = algebraMap (ZMod p) R (character hp g))
  (D' : OldContinuous.Data C' f χ') (y : OldContinuous.Columns C' ι)
  (hL : μ = ν) (hx : x.global = y.global)

include hL hx in
theorem uncorrected_eq :
    uncorrected M hp odd C cyclo D x = uncorrected M' hp odd C' cyclo' D' y := by
  have hc : D.cycles x = D'.cycles y := by
    apply cycles_ext
    · exact hL
    · exact MonoidHom.ext (fun g => (cyclo g).trans (cyclo' g).symm)
    · exact hx
  have he := common_choice hc (A := OldContinuous.places C) (A' := OldContinuous.places C')
    (D.fibre x) (D'.fibre y) (D.positive x) (D'.positive y)
    (old_injective point M hp odd C cyclo) (old_injective point M' hp odd C' cyclo')
  exact congrArg (fun w => w.symmetrize (half_spec (R := R) odd)) he

omit [FiniteDimensional (ZMod p) R] in
private theorem corrected_eq {c c' : Cochain f (GKS (supQ s)) ι}
    (hc : c = c') (h : ∀ g, c.χ g = algebraMap (ZMod p) R (character hp g))
    (h' : ∀ g, c'.χ g = algebraMap (ZMod p) R (character hp g)) :
    corrected hp U c h = corrected hp U c' h' := by
  subst c'
  rfl

include hL hx in
theorem oldTable_eq :
    oldTable M hp odd C cyclo D x U = oldTable M' hp odd C' cyclo' D' y U :=
  corrected_eq hp U (uncorrected_eq M hp odd C cyclo D x M' C' cyclo' D' y hL hx)
    cyclo cyclo'

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.common_choice
#print axioms ECPoints.Global.Prime.Excision.History.oldTable_eq
