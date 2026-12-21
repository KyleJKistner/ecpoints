import Bridge.SupportPower
import Bridge.SupportReciprocity

/-!
# Global ordinary tests imply the archived compact cohomology hypotheses

The two tests are imposed on the enlarged support. Scalar reciprocity
is also needed there only. The Euler counts and the scalar realization
of trace-zero tuples are required at the original support.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 10500

namespace ECPoints.Global.Support
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization ScalarRealization.Compact Subcomplex
open Function Module Representation ECPoints.Local.Unramified
open OAI.NumberTheory.Transcendence Modularity.Def Modularity.Def.LocalEP
open SylowPower
open scoped Topology
attribute [local instance] factInterp

variable {Γ Ω S T : Type} [Group Γ] [TopologicalSpace Γ] [Group Ω] [TopologicalSpace Ω]
  {A : Sites Γ T} [∀ v, TopologicalSpace (A.D v)]
  {π : Γ →* Ω} (R : Support A π S)

variable {p : Nat.Primes} {V Q : Type} [AddCommGroup V] [Module (ZMod p) V]
  [Finite V] [Group Q] [Finite Q] (φ : Ω →* Q) (P : Sylow p Q)
  {μ : Representation (ZMod p) Ω V}
local notation "k" => ZMod p
local notation "X" => Q ⧸ (P : Subgroup Q)

variable [IsTopologicalGroup Γ] [IsTopologicalGroup Ω]
  (G : Diagram R.sites μ (𝓝) (fun _ => 𝓝))
  (J : Diagram A (μ.comp π) (𝓝) (fun _ => 𝓝))
  (lc : IsLocallyConstant φ)

variable [Fintype T] [Fintype (Q ⧸ (P : Subgroup Q))]
  [∀ v, IsTopologicalGroup (A.D v)] [∀ v, CompactSpace (A.D v)]
  [∀ v, TotallyDisconnectedSpace (A.D v)]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)] {f : Translation.Form (ZMod p) V}
  {χ : Ω →* ZMod p}
  (s : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (pair : ∀ x y, B x y = f.pair x y)
  (ℓ : T → Nat.Primes) (b : ∀ v, Local.FieldBase p (ℓ v) (A.D v))
  (agree : ∀ v g, χ (π (A.loc v g)) = ((b v).w g).val)
  (deg : ∀ v ∉ Set.range R.old, Degree (A.inertia v) (A.fr v))
  (away : ∀ v ∉ Set.range R.old, (b v).deg = 0)
  (H : Conditions (χ.comp π) (𝓝))
  (K : ∀ v, Conditions ((χ.comp π).comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[ZMod p] ZMod p)
  (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (J.loc v) a) = 0)
  (hi : ∀ v, Injective (I v))

variable [CompactSpace Ω] [Fintype S]

include pair agree deg away recip hi in
theorem cohomology {w : Ω →* (ZMod p)ˣ} (counts : ScalarCounts p w)
    (sur : Surjective φ) (hw : φ.ker ≤ w.ker)
    (hm : φ.ker ≤ μ.ker) (hχ : φ.ker ≤ χ.ker)
    (dim : finrank k V = 2) (odd : (2:k) ≠ 0)
    (degree : ∑ v, (b v).deg = 1)
    (L : Conditions χ (𝓝))
    (ex : ScalarRealization.Compact.Exact L (fun i => K (R.old i)) G.loc (fun i => I (R.old i)))
    (ordinary : Flag.Ordinary (small (φ.comp π) P J (lc.comp_continuous R.quotient.continuous)))
    (silent : ∀ x, (∀ g, μ g x = x) → x = 0)
    (dims : ∀ v, finrank k (HAt R.sites μ (fun _ => 𝓝) v) ≤ 2 * finrank k (positiveAt G v)) :
    Cohomology G s L (fun i => K (R.old i)) (fun i => I (R.old i)) := by
  let : Nonempty S := ⟨R.q₀⟩
  have pt := R.injective_power φ P G J lc s B pair ℓ b agree deg away H K I recip hi
    sur hm hχ dim odd ordinary
  have old := R.reciprocity deg H L K I J.loc G.loc recip
  have d := (R.sum_old (fun v => (b v).deg) away).trans degree
  exact SylowPower.cohomology φ P G lc (ℓ ∘ R.old) (fun i => b (R.old i))
    (fun i => agree (R.old i)) s B pair L (fun i => K (R.old i)) (fun i => I (R.old i))
    counts sur hw hm hχ d old ex (fun i => hi (R.old i)) pt silent dims

end ECPoints.Global.Support

#print axioms ECPoints.Global.Support.cohomology
