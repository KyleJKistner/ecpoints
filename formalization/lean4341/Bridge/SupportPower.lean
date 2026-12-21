import Bridge.SupportDescent
import Bridge.SylowFlag

/-!
# Raw compact injection from the two ordinary enlarged-support tests

The same quotient Δ and Sylow subgroup P are used throughout.
The module (V^X) over the old group pulls back to the coset power
of the inflated V over the larger group. Their actions agree via
the inverse law for the quotient homomorphism.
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

omit [TopologicalSpace Ω] in
theorem trace_transport {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    [StarRing k] [TrivialStar k] {ξ : Γ →* k}
    {tr : A.Top k →ₗ[k] k} (kill : Descends A ξ tr (𝓝) (fun _ => 𝓝))
    {ν ν' : Representation k Γ W} (e : ν = ν')
    (J : Diagram A ν (𝓝) (fun _ => 𝓝)) (J' : Diagram A ν' (𝓝) (fun _ => 𝓝))
    {F : Translation.Form k W}
    (s : ∀ g x y, F.pair (ν g x) (ν g y) = ξ g * F.pair x y)
    (s' : ∀ g x y, F.pair (ν' g x) (ν' g y) = ξ g * F.pair x y) :
    Injective (traced J kill s) → Injective (traced J' kill s') := by
  subst ν'
  exact fun h => h

variable {p : Nat.Primes} {V Q : Type} [AddCommGroup V] [Module (ZMod p) V]
  [Finite V] [Group Q] [Finite Q] (φ : Ω →* Q) (P : Sylow p Q)
  {μ : Representation (ZMod p) Ω V}
local notation "k" => ZMod p
local notation "X" => Q ⧸ (P : Subgroup Q)

omit [TopologicalSpace Ω] [TopologicalSpace Γ] [Finite Q] [Finite V] in
theorem power_eq (π : Γ →* Ω) (μ : Representation k Ω V) :
    power (φ.comp π) P (μ.comp π) = (power φ P μ).comp π := by
  ext g x t
  change μ (π g) (x (φ (π g⁻¹) • t)) = μ (π g) (x (φ (π g)⁻¹ • t))
  rw [map_inv π g]

variable [IsTopologicalGroup Γ] [IsTopologicalGroup Ω]
  (G : Diagram R.sites μ (𝓝) (fun _ => 𝓝))
  (J : Diagram A (μ.comp π) (𝓝) (fun _ => 𝓝))
  (lc : IsLocallyConstant φ)

def enlargedPower : Diagram A ((power φ P μ).comp π) (𝓝) (fun _ => 𝓝) where
  mul := J.mul
  local_mul := J.local_mul
  loc := J.loc
  act := fun g => R.quotient.continuous.continuousAt
    ((auxiliary φ P G lc).act (π g))
  pos := fun _ => Positive.silent _ _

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

include pair agree deg away recip hi in
theorem injective_power (sur : Surjective φ) (hm : φ.ker ≤ μ.ker) (hχ : φ.ker ≤ χ.ker)
    (dim : finrank k V = 2) (odd : (2:k) ≠ 0)
    (ordinary : Flag.Ordinary (small (φ.comp π) P J (lc.comp_continuous R.quotient.continuous))) :
    InjectivePower φ P G lc s := by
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
  exact descend_injective R (auxiliary φ P G lc) D' (scale φ P s)
    (Diagonal.perfect X B) (Diagonal.agrees X B f pair) ℓ b agree deg away zero H K I recip hi big

end ECPoints.Global.Support

#print axioms ECPoints.Global.Support.injective_power
