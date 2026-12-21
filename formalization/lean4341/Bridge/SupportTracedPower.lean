import Bridge.SupportTraced

/-!
# Traced injection on the coset power before scalar exactness

Use the recorded quotient unchanged at both supports. The local
coordinates on the smaller support are obtained by restriction.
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

variable [Fintype S] (L : Conditions χ (𝓝))

include pair agree deg away recip hi in
theorem traced_power (van : Vanishing χ (𝓝)) (sur : Surjective φ) (hm : φ.ker ≤ μ.ker) (hχ : φ.ker ≤ χ.ker)
    (dim : finrank k V = 2) (odd : (2:k) ≠ 0)
    (ordinary : Flag.Ordinary (small (φ.comp π) P J (lc.comp_continuous R.quotient.continuous))) :
    Injective (traced (auxiliary φ P G lc) (Data.ofLocal R.sites L (fun i => K (R.old i))
      G.loc (fun i => I (R.old i)) (R.reciprocity deg H L K I J.loc G.loc recip)).base_descends
      (scale φ P s)) := by
  let ψ := φ.comp π
  have hp : IsLocallyConstant ψ := lc.comp_continuous R.quotient.continuous
  have hm' : ψ.ker ≤ (μ.comp π).ker := fun _ h => hm (show π _ ∈ φ.ker from h)
  have hc' : ψ.ker ≤ (χ.comp π).ker := fun _ h => hχ (show π _ ∈ φ.ker from h)
  have σ : ∀ g x y, f.pair ((μ.comp π) g x) ((μ.comp π) g y) =
      (χ.comp π) g * f.pair x y := fun g => s (π g)
  let D := auxiliary ψ P J hp
  let D' := enlargedPower R φ P G J lc
  let kill := (Data.ofLocal A H K J.loc I recip).base_descends
  have inj := enlarged ψ P J hp σ B pair ℓ b agree H K I recip hi
    (sur.comp R.quotient.surjective) hm' hc' dim odd ordinary
  have big := trace_transport kill (power_eq φ P π μ) D D' (scale ψ P σ)
    (fun g => scale φ P s (π g)) inj
  have zero (v : T) (_ : v ∉ Set.range R.old) :
      LocalEP.D (b v).deg (((power φ P μ).comp π).comp (A.loc v)) = 0 := by
    rw [← power_eq]
    exact local_zero ψ P J hp ℓ b agree hm' hc' v
  exact descend_traced R (auxiliary φ P G lc) D' (scale φ P s)
    (Diagonal.perfect X B) (Diagonal.agrees X B f pair) ℓ b agree deg away zero H K I recip hi L van big

end ECPoints.Global.Support

#print axioms ECPoints.Global.Support.traced_power
