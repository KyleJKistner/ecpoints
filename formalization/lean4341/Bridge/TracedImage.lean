import Bridge.GlobalPerfect

/-!
# The fixed-vector equations from traced injection alone

No comparison from a scalar trace to raw compact H³ and no
surjectivity of the scalar image hyperplane are needed here.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000

namespace ECPoints.Global
open OAI.NumberTheory.Transcendence Modularity.Def Modularity.Def.LocalEP
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail
  ScalarRealization ScalarRealization.Compact Subcomplex ArithDual
open Function Module Representation
open scoped Topology
attribute [local instance] factInterp

variable {p : Nat.Primes} {Γ V S : Type} [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  {A : Sites Γ S} [∀ v, TopologicalSpace (A.D v)] [∀ v, IsTopologicalGroup (A.D v)]
  {μ : Representation (ZMod p) Γ V} {χ : Γ →* ZMod p}
  (G : Diagram A μ (𝓝) (fun _ => 𝓝))
  (q : S → Nat.Primes) (b : ∀ v, Local.FieldBase p (q v) (A.D v))
  (agree : ∀ v g, χ (A.loc v g) = ((b v).w g).val)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
  (sim : ∀ g x y, B (μ g x) (μ g y) = χ g * B x y)
local notation "k" => ZMod p

variable [Fintype S]
variable [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {f : Translation.Form (ZMod p) V}
  (scale : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
  (pair : ∀ x y, B x y = f.pair x y)
  (H : Conditions χ (𝓝)) (K : ∀ v, Conditions (χ.comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[ZMod p] ZMod p)
  (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) a) = 0)

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [Nonempty S]
  {w : Γ →* (ZMod p)ˣ} (C : ScalarCounts p w)
  (hi : ∀ v, Injective (I v))
  (deg : ∑ v, (b v).deg = 1)
  (zero : ∀ v, D (b v).deg (μ.comp (A.loc v)) = 0)
  (pt : Injective (traced G (Data.ofLocal A H K G.loc I recip).base_descends scale))

include recip C hi deg zero pt pair agree in
theorem image_of_traced (bal : defect μ = 0) :
    (∀ a, a ∈ LinearMap.range (restrictionH2 G) ↔
      ∀ x, tests G q b agree B (pair_sim B scale pair) K I x a = 0) ∧
    finrank k μ.invariants + finrank k (LinearMap.range (restrictionH2 G)) =
      finrank k (∀ v, LocalH2 G v) := by
  have : ∀ v, Finite (HAt A μ (fun _ => 𝓝) v) := fun v => (site_finite G q b v).1
  have : ∀ v, Finite (LocalH2 G v) := fun v => (site_finite G q b v).2
  have : ∀ v, FiniteDimensional k (HAt A μ (fun _ => 𝓝) v) :=
    fun _ => by infer_instance
  have : FiniteDimensional k (LocalH1 A μ (fun _ => 𝓝)) := finite_of_places A μ (fun _ => 𝓝)
  have : Finite (PlaceH1 μ (𝓝)) := C.finite_first G.act
  have : Finite (H2 G) := C.finite_second G.mul G.act
  let σ := Data.ofLocal A H K G.loc I recip
  have dual := site_tate G q b agree B scale pair K
  have tate : Injective (localAdjoint G.action σ.base_descends scale) :=
    (adjoint_injective_iff G.action σ.base_descends scale).mpr
      (nondegenerate_of_places f σ (placeDual H scale G K I recip hi dual))
  have gl : 2 * finrank k (PlaceH1 μ (𝓝)) =
      2 * (finrank k (H2 G) + finrank k μ.invariants) + finrank k V :=
    global_rank (C.finiteZ ((IsLocallyConstant.iff_eventually_eq _).mpr G.act)) G.mul G.act bal
  have sim := pair_sim B scale pair
  have lo := local_total G q b agree B sim deg zero
  let v := Classical.arbitrary S
  have obs := Obstruction.fixed_bound G H K I (fun v => LocalCup.ofField (b v))
    agree recip B sim v (hi v)
  obtain ⟨he,_⟩ := (CompactRank.squeeze (connecting G) (projection G) (restrictionH2 G)
    (localAdjoint G.action σ.base_descends scale) tate (connecting_isotropic G scale σ.base_descends)
    (projection_connecting G) (projection_lift G) (traced G σ.base_descends scale)
    pt (finrank k μ.invariants) obs).2 (by omega)
  exact ⟨Obstruction.image_iff G H K I (fun v => LocalCup.ofField (b v)) agree
      (Obstruction.fixed B) (Obstruction.fixed_equiv B sim) recip
      (Obstruction.fixed_injective B) v (hi v) he,he⟩

end ECPoints.Global

#print axioms ECPoints.Global.image_of_traced
