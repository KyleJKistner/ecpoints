import Bridge.SupportPolar
import Bridge.SupportCup
import Bridge.SupportUnramified
import Bridge.FlagFields

/-!
# Shrinking support for compact left injectivity

Start at enlarged support with a traced injection, normalized scalar
coordinates and ordinary reciprocity. The conclusion uses the raw
compact H³ at the smaller support. Neither scalar trace injectivity
nor compatibility of traces across supports is a hypothesis.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8500

namespace ECPoints.Global.Support
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization ScalarRealization.Compact
open Function Module Representation ECPoints.Local.Unramified
open OAI.NumberTheory.Transcendence Modularity.Def Modularity.Def.LocalEP
open scoped Topology
attribute [local instance] factInterp

variable {p : Nat.Primes} {V Γ Ω S T : Type} [AddCommGroup V] [Module (ZMod p) V]
  [Finite V] [Group Γ] [TopologicalSpace Γ] [Group Ω] [TopologicalSpace Ω] [Fintype T]
  {A : Sites Γ T} [∀ v, TopologicalSpace (A.D v)]
  [∀ v, IsTopologicalGroup (A.D v)] [∀ v, CompactSpace (A.D v)]
  [∀ v, TotallyDisconnectedSpace (A.D v)]
  {π : Γ →* Ω} {μ : Representation (ZMod p) Ω V}
  (R : Support A π S) (G : Diagram R.sites μ (𝓝) (fun _ => 𝓝))
  (J : Diagram A (μ.comp π) (𝓝) (fun _ => 𝓝))
  [StarRing (ZMod p)] [TrivialStar (ZMod p)] {f : Translation.Form (ZMod p) V}
  {χ : Ω →* ZMod p}
  (s : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (pair : ∀ x y, B x y = f.pair x y)
  (q : T → Nat.Primes) (b : ∀ v, Local.FieldBase p (q v) (A.D v))
  (agree : ∀ v g, χ (π (A.loc v g)) = ((b v).w g).val)
  (deg : ∀ v ∉ Set.range R.old, Degree (A.inertia v) (A.fr v))
  (away : ∀ v ∉ Set.range R.old, (b v).deg = 0)
  (zero : ∀ v ∉ Set.range R.old, D (b v).deg ((μ.comp π).comp (A.loc v)) = 0)
  (H : Conditions (χ.comp π) (𝓝))
  (K : ∀ v, Conditions ((χ.comp π).comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[ZMod p] ZMod p)
  (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (J.loc v) a) = 0)
  (hi : ∀ v, Injective (I v))
local notation "k" => ZMod p

include pair agree deg away zero hi in
theorem descend_injective
    (big : Injective (traced J (Data.ofLocal A H K J.loc I recip).base_descends
      (f := f) (fun g => s (π g)))) :
    Injective (compactCup G s) := by
  let ν := μ.comp π
  have σ : ∀ g x y, f.pair (ν g x) (ν g y) = (χ.comp π) g * f.pair x y :=
    fun g => s (π g)
  have : ∀ v, Finite (HAt A ν (fun _ => 𝓝) v) := fun v => (site_finite J q b v).1
  have : ∀ v, FiniteDimensional k (HAt A ν (fun _ => 𝓝) v) :=
    fun _ => by infer_instance
  have : FiniteDimensional k (LocalH1 A ν (fun _ => 𝓝)) := finite_of_places A ν (fun _ => 𝓝)
  have tate : Injective (transfer J σ H K I recip) :=
    Flag.tate J J q b agree σ B pair H K I recip hi
  have sites (v : T) : Injective (atPair J σ K I v) := by
    intro x y h
    exact site_tate J q b agree B σ pair K v
      (LinearMap.ext fun z => hi v (LinearMap.congr_fun h z))
  have self (v : T) (hv : v ∉ Set.range R.old) (x : LocalAt A ν v) :
      x ∈ unram A ν v ↔ ∀ y ∈ unram A ν v, atPair J σ K I v x y = 0 :=
    UnramifiedCup.perp (deg v hv) (J.action v) (K v) (fun g => σ (A.loc v g))
      (b v) (agree v) B pair (I v) (hi v) (away v hv) (zero v hv) x
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  obtain ⟨z,rfl⟩ := cls_surjective _ _ c
  obtain ⟨w,lift⟩ := extend_cycle R G J deg z
  have h (x : placeCycles μ (𝓝)) : table G f z x ∈ ScalarRealization.Compact.B
      R.sites χ (𝓝) (fun _ => 𝓝) :=
    (cycleCup_zero G s z x).mp
      (LinearMap.congr_fun hc ((placeBoundaries μ (𝓝)).mkQ x))
  let kill := (Data.ofLocal A H K J.loc I recip).base_descends
  obtain ⟨u,hu,eq⟩ := correct H K I R J σ recip sites self tate (compactClass J w) (by
    intro x
    have he := inflate_boundary R G J s deg H.lc lift x (h x)
    exact zero_on_B kill he)
  exact descend R G J lift hu (big eq)

end ECPoints.Global.Support

#print axioms ECPoints.Global.Support.descend_injective
