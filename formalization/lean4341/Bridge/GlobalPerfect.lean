import Bridge.GlobalObstruction
import Bridge.GlobalEuler
import Selmer.ArithDual

/-!
# The balanced compact adjoint and its exact degree-two equations

Turn the injective half of compact duality on a balanced finite
representation into a perfect pairing. Identify the obstruction to
prescribing arbitrary local H² classes by the fixed vectors, including
when these are nonzero. This uses only the archive's two compact
inclusions, the scalar statements and the local FieldBase theory.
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

include b in
theorem site_finite (v : S) : Finite (HAt A μ (fun _ => 𝓝) v) ∧ Finite (LocalH2 G v) := by
  have lc := (IsLocallyConstant.iff_eventually_eq _).mpr (G.action v)
  obtain ⟨hz,hh⟩ := Local.Top.both (b v) lc
  exact ⟨first_finite hz,Finite.of_injective _
    (Local.Tail.comparison (G.local_mul v) (G.action v)).injective⟩

include agree sim in
theorem site_rank (v : S) (zero : D (b v).deg (μ.comp (A.loc v)) = 0) :
    finrank k (HAt A μ (fun _ => 𝓝) v) =
      2 * finrank k (LocalH2 G v) + (b v).deg * finrank k V := by
  apply local_rank (b v) B _ (G.local_mul v) (G.action v) zero
  intro g x y
  rw [MonoidHom.comp_apply,sim,agree]
  rfl

variable [Fintype S]

include agree sim in
theorem local_total (deg : ∑ v, (b v).deg = 1)
    (zero : ∀ v, D (b v).deg (μ.comp (A.loc v)) = 0) :
    finrank k (LocalH1 A μ (fun _ => 𝓝)) =
      2 * finrank k (∀ v, LocalH2 G v) + finrank k V := by
  have : ∀ v, Finite (HAt A μ (fun _ => 𝓝) v) := fun v => (site_finite G q b v).1
  have : ∀ v, Finite (LocalH2 G v) := fun v => (site_finite G q b v).2
  have : ∀ v, Module.Free k (HAt A μ (fun _ => 𝓝) v) := fun _ => by infer_instance
  have : ∀ v, Module.Free k (LocalH2 G v) := fun _ => by infer_instance
  rw [(localEquiv A μ (fun _ => 𝓝)).finrank_eq,finrank_pi_fintype,finrank_pi_fintype]
  simp_rw [fun v => site_rank G q b agree B sim v (zero v)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,deg,one_mul]

variable [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {f : Translation.Form (ZMod p) V}
  (scale : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
  (pair : ∀ x y, B x y = f.pair x y)
  (H : Conditions χ (𝓝)) (K : ∀ v, Conditions (χ.comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[ZMod p] ZMod p)
  (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) a) = 0)

omit [Fintype S] [TopologicalSpace Γ] [Finite V] [TrivialStar (ZMod p)] in
include pair scale in
theorem pair_sim (g : Γ) (x y : V) : B (μ g x) (μ g y) = χ g * B x y := by
  rw [pair,pair,scale]

omit [Fintype S] in
include agree pair in
theorem site_tate (v : S) :
    Injective (localCup (G.action v) (K v) (f := f) (fun g => scale (A.loc v g))) :=
  LocalCup.injective (LocalCup.ofField (b v)) B (G.action v) (K v)
    (fun g => scale (A.loc v g)) pair (agree v)


/-- The concrete linear equations governing localization. -/
def tests :=
  Obstruction.test G K I (fun v => LocalCup.ofField (b v)) agree
    (Obstruction.fixed B) (Obstruction.fixed_equiv B sim)

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [Nonempty S]
  {w : Γ →* (ZMod p)ˣ} (C : ScalarCounts p w)
  (ex : ScalarRealization.Compact.Exact H K G.loc I)
  (hi : ∀ v, Injective (I v))
  (deg : ∑ v, (b v).deg = 1)
  (zero : ∀ v, D (b v).deg (μ.comp (A.loc v)) = 0)
  (pt : Injective (compactCup G scale))

include recip C ex hi deg zero pt pair agree in
theorem perfect_of_balance (bal : defect μ = 0) :
    Bijective (compactCup G scale) ∧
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
  have detect : ∀ z ∈ Z A χ (𝓝) (fun _ => 𝓝), σ.base z = 0 →
      z ∈ ScalarRealization.Compact.B A χ (𝓝) (fun _ => 𝓝) :=
    fun _ => scalar_kernel H K G.loc I recip (scalar_CD H C.cd) ex
  have gl : 2 * finrank k (PlaceH1 μ (𝓝)) =
      2 * (finrank k (H2 G) + finrank k μ.invariants) + finrank k V :=
    global_rank (C.finiteZ ((IsLocallyConstant.iff_eventually_eq _).mpr G.act)) G.mul G.act bal
  have sim := pair_sim B scale pair
  have lo := local_total G q b agree B sim deg zero
  let v := Classical.arbitrary S
  have obs := Obstruction.fixed_bound G H K I (fun v => LocalCup.ofField (b v))
    agree recip B sim v (hi v)
  obtain ⟨he,_,_,_,hc⟩ := (CompactRank.squeeze (connecting G) (projection G) (restrictionH2 G)
    (localAdjoint G.action σ.base_descends scale) tate (connecting_isotropic G scale σ.base_descends)
    (projection_connecting G) (projection_lift G) (traced G σ.base_descends scale)
    (traced_injective G σ.base_descends scale detect pt) (finrank k μ.invariants) obs).2 (by omega)
  exact ⟨(perfect_of_post (traceClass σ.base_descends) (compactCup G scale)
      (traceClass_injective σ.base_descends detect) pt ⟨True.intro,hc.2⟩).2,
    Obstruction.image_iff G H K I (fun v => LocalCup.ofField (b v)) agree
      (Obstruction.fixed B) (Obstruction.fixed_equiv B sim) recip
      (Obstruction.fixed_injective B) v (hi v) he,he⟩

end ECPoints.Global

#print axioms ECPoints.Global.perfect_of_balance
