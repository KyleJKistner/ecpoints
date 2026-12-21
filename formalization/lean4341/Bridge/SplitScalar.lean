import Bridge.ScalarSummand
import Bridge.SplitPlane

/-!
# Scalar exactness from the split plane at the original support

All fixed-vector equations hold for diagonal Tate-valued tuples
whose scalar coordinates sum to zero.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9500

namespace ECPoints.Global.SplitPlane
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization ScalarRealization.Compact Subcomplex
open Function Module Representation
open OAI.NumberTheory.Transcendence Modularity.Def Modularity.Def.LocalEP
open SylowPower
open scoped Topology
attribute [local instance] factInterp

variable {Ω S : Type} [Group Ω] [TopologicalSpace Ω] [IsTopologicalGroup Ω] [CompactSpace Ω]
  {A : Sites Ω S} [∀ v, TopologicalSpace (A.D v)] [∀ v, IsTopologicalGroup (A.D v)]
  [Fintype S] [Nonempty S] {p : Nat.Primes} {Q : Type} [Group Q] [Finite Q]
  (φ : Ω →* Q) (P : Sylow p Q) [Fintype (Q ⧸ (P : Subgroup Q))]
  {χ : Ω →* ZMod p} (lc : IsLocallyConstant φ)
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  (G : Diagram A (rep χ) (𝓝) (fun _ => 𝓝))
  (ℓ : S → Nat.Primes) (b : ∀ v, Local.FieldBase p (ℓ v) (A.D v))
  (agree : ∀ v g, χ (A.loc v g) = ((b v).w g).val)
  (H : Conditions χ (𝓝)) (K : ∀ v, Conditions (χ.comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[ZMod p] ZMod p)
  (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) a) = 0)
  (hi : ∀ v, Injective (I v))
local notation "k" => ZMod p
local notation "X" => Q ⧸ (P : Subgroup Q)

include agree hi in
theorem exactness {w : Ω →* (ZMod p)ˣ} (C : ScalarCounts p w)
    (sur : Surjective φ) (hw : φ.ker ≤ w.ker) (hχ : φ.ker ≤ χ.ker)
    (total : ∑ v, (b v).deg = 1)
    (pt : Injective (traced (auxiliary φ P G lc) (Data.ofLocal A H K G.loc I recip).base_descends
      (SylowPower.scale φ P (scale χ)))) :
    ScalarRealization.Compact.Exact H K G.loc I := by
  let := MulAction.compHom X φ
  let J := auxiliary φ P G lc
  let B := Diagonal.perfect X (Hyper.perfect (mult k))
  have pair := Diagonal.agrees X (Hyper.perfect (mult k)) (Hyper.form (mult k))
    (Hyper.agrees (mult k))
  have s := SylowPower.scale φ P (scale χ)
  have hm := hχ.trans (ker_le χ)
  have bal := C.permute_balance lc sur hw P hm
  have zero := local_zero φ P G lc ℓ b agree hm hχ
  have image := (image_of_traced J ℓ b agree B s pair H K I recip C hi total zero pt bal).1
  exact Obstruction.scalar_exact J H K I (fun v => LocalCup.ofField (b v))
    agree B (pair_sim B s pair) _ (eigen X χ) hi image (fixed X χ) (one X χ (unit P))

end ECPoints.Global.SplitPlane

#print axioms ECPoints.Global.SplitPlane.exactness
