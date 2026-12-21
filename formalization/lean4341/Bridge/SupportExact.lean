import Bridge.SupportTracedPower
import Bridge.SplitScalar
import Bridge.SupportFinal

/-!
# The arithmetic witness and Euler counts suffice

After enlarged-support detection, shrink the split plane under
the trace. Its localization equations supply the scalar realization
used by the original raw compact comparison for every plane.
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

namespace Witness
variable {R φ P lc sur} (E : Witness R φ P lc sur χ)
  [Fintype S] [CompactSpace Ω] [Fintype (Q ⧸ (P : Subgroup Q))]
  [∀ v, CompactSpace (A.D v)] [∀ v, TotallyDisconnectedSpace (A.D v)]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  (L : Conditions χ (𝓝))
  {w : Ω →* (ZMod p)ˣ} (C : ScalarCounts p w)
  (hw : φ.ker ≤ w.ker) (hχ : φ.ker ≤ χ.ker) (odd : (2 : ZMod p) ≠ 0)

omit [IsTopologicalGroup Γ] [IsTopologicalGroup Ω] [∀ v, IsTopologicalGroup (A.D v)]
  [Finite Q] [Fintype S] [CompactSpace Ω] [Fintype (Q ⧸ (P : Subgroup Q))]
  [∀ v, CompactSpace (A.D v)] [∀ v, TotallyDisconnectedSpace (A.D v)]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)] in
include E in
theorem old_cont (i : S) : Continuous (R.sites.loc i) :=
  R.quotient.continuous.comp (E.cont (R.old i))

def plane : Diagram R.sites (SplitPlane.rep χ) (𝓝) (fun _ => 𝓝) :=
  SplitPlane.diagram χ (μ := scalar p Ω)
    { mul := mul_nhds
      local_mul := fun _ => mul_nhds
      loc := fun i _ => (E.old_cont i).continuousAt
      act := fun _ => Filter.Eventually.of_forall fun _ => rfl
      pos := fun _ => Positive.silent _ _ } L.lc

include C hw hχ odd in
theorem exactness :
    ScalarRealization.Compact.Exact (A := R.sites) L (fun i => E.K (R.old i))
      (fun i _ => (E.old_cont i).continuousAt) (fun i => E.I (R.old i)) := by
  let : Nonempty S := ⟨R.q₀⟩
  let G := E.plane L
  let J := E.enlargedDiagram G
  have hm := hχ.trans (SplitPlane.ker_le χ)
  have pt := R.traced_power φ P G J lc (SplitPlane.scale χ)
    (Hyper.perfect (SplitPlane.mult k)) (Hyper.agrees (SplitPlane.mult k))
    E.ℓ E.b E.agree E.deg E.away E.H E.K E.I E.recip E.hi L (scalar_CD L C.cd)
    sur hm hχ SplitPlane.dimension odd (E.ordinary G hχ)
  have total := (R.sum_old (fun v => (E.b v).deg) E.away).trans E.total
  exact SplitPlane.exactness φ P lc G (E.ℓ ∘ R.old) (fun i => E.b (R.old i))
    (fun i => E.agree (R.old i)) L (fun i => E.K (R.old i)) (fun i => E.I (R.old i))
    (R.reciprocity E.deg E.H L E.K E.I J.loc G.loc E.recip) (fun i => E.hi (R.old i))
    C sur hw hχ total pt

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  {μ : Representation (ZMod p) Ω V}
  (G : Diagram R.sites μ (𝓝) (fun _ => 𝓝))
  {f : Translation.Form (ZMod p) V}
  (s : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (pair : ∀ x y, B x y = f.pair x y)

include C hw hχ odd pair in
theorem cohomology (hm : φ.ker ≤ μ.ker) (dim : finrank k V = 2)
    (silent : ∀ x, (∀ g, μ g x = x) → x = 0)
    (dims : ∀ v, finrank k (HAt R.sites μ (fun _ => 𝓝) v) ≤ 2 * finrank k (positiveAt G v)) :
    Cohomology G s L (fun i => E.K (R.old i)) (fun i => E.I (R.old i)) :=
  R.cohomology φ P G (E.enlargedDiagram G) lc s B pair E.ℓ E.b E.agree E.deg E.away
    E.H E.K E.I E.recip E.hi C sur hw hm hχ dim odd E.total L
    (E.exactness L C hw hχ odd) (E.ordinary G hχ) silent dims

end Witness
end ECPoints.Global.Support

#print axioms ECPoints.Global.Support.Witness.exactness
#print axioms ECPoints.Global.Support.Witness.cohomology
