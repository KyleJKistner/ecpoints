import Bridge.SupportPower
import Bridge.SupportReciprocity
import Bridge.SylowOrdinary
import Bridge.ScalarTransfer

/-!
# One enlargement for all coefficient planes on a fixed finite quotient

The field data and scalar stabilizer tests do not depend on the
residual plane. A witness can therefore be reused for the split plane.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 9500

namespace ECPoints.Global.Support
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization ScalarRealization.Compact Subcomplex
open Function Module Representation ECPoints.Local.Unramified
open OAI.NumberTheory.Transcendence Modularity.Def Modularity.Def.LocalEP
open SylowPower
open scoped Topology
attribute [local instance] factInterp

variable {Γ Ω S T : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Group Ω] [TopologicalSpace Ω] [IsTopologicalGroup Ω]
  {A : Sites Γ T} [∀ v, TopologicalSpace (A.D v)] [∀ v, IsTopologicalGroup (A.D v)]
  {π : Γ →* Ω} (R : Support A π S) [Fintype T]
  {p : Nat.Primes} {Q : Type} [Group Q] [Finite Q] (φ : Ω →* Q) (P : Sylow p Q)
  {χ : Ω →* ZMod p} (lc : IsLocallyConstant φ) (sur : Surjective φ)
local notation "k" => ZMod p
local notation "X" => Q ⧸ (P : Subgroup Q)

structure Witness (χ : Ω →* ZMod p) where
  cont : ∀ v, Continuous (A.loc v)
  ℓ : T → Nat.Primes
  b : ∀ v, Local.FieldBase p (ℓ v) (A.D v)
  agree : ∀ v g, χ (π (A.loc v g)) = ((b v).w g).val
  deg : ∀ v ∉ Set.range R.old, Degree (A.inertia v) (A.fr v)
  away : ∀ v ∉ Set.range R.old, (b v).deg = 0
  total : ∑ v, (b v).deg = 1
  H : Conditions (χ.comp π) (𝓝)
  K : ∀ v, Conditions ((χ.comp π).comp (A.loc v)) (𝓝)
  I : ∀ v, (K v).H2 →ₗ[ZMod p] ZMod p
  hi : ∀ v, Injective (I v)
  recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v)
    (fun _ => (cont v).continuousAt) a) = 0
  tests : let := MulAction.compHom X (φ.comp π)
          PermutationTest.Tests A (orbit (φ.comp π) P (lc.comp_continuous R.quotient.continuous)
            (sur.comp R.quotient.surjective)) p

namespace Witness

variable {R φ P lc sur} (D : Witness R φ P lc sur χ)
  {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {μ : Representation (ZMod p) Ω V}
  (G : Diagram R.sites μ (𝓝) (fun _ => 𝓝))

def enlargedDiagram : Diagram A (μ.comp π) (𝓝) (fun _ => 𝓝) where
  mul := mul_nhds
  local_mul := fun _ => mul_nhds
  loc := fun v _ => (D.cont v).continuousAt
  act := fun g => R.quotient.continuous.continuousAt (G.act (π g))
  pos := fun _ => Positive.silent _ _

variable [Fintype (Q ⧸ (P : Subgroup Q))]
  (hχ : φ.ker ≤ χ.ker)

omit [IsTopologicalGroup Ω] in
include hχ in
theorem ordinary : Flag.Ordinary
    (small (φ.comp π) P (D.enlargedDiagram G) (lc.comp_continuous R.quotient.continuous)) :=
  SylowPower.ordinary (χ := χ.comp π) (φ.comp π) P (D.enlargedDiagram G) _
    D.ℓ D.b D.agree (sur.comp R.quotient.surjective)
    (fun _ h => hχ (show π _ ∈ φ.ker from h)) D.total D.tests

variable [Finite V] [∀ v, CompactSpace (A.D v)] [∀ v, TotallyDisconnectedSpace (A.D v)]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)] {f : Translation.Form (ZMod p) V}
  (s : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (pair : ∀ x y, B x y = f.pair x y)

include D hχ pair in
theorem raw (hm : φ.ker ≤ μ.ker) (dim : finrank k V = 2) (odd : (2:k) ≠ 0) :
    InjectivePower φ P G lc s :=
  R.injective_power φ P G (D.enlargedDiagram G) lc s B pair D.ℓ D.b D.agree D.deg D.away
    D.H D.K D.I D.recip D.hi sur hm hχ dim odd (D.ordinary G hχ)

end Witness
end ECPoints.Global.Support

#print axioms ECPoints.Global.Support.Witness.raw
