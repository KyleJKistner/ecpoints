import Bridge.NorthCohomology
import Selmer.ResidualSelmerEquiv

/-!
# Arbitrary local conditions on the residual representation

The conditions can come from a twisted tuple, independently at each
place. Outside the retained set they must be unramified. At each
retained place it suffices to compare the two tests on closed cochains.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve Selmer Primitive Bar Boundary ContinuousFibre ResidualRows
open ECPoints.Local.Points FibreSubgroup AllPlaces
open scoped Classical ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {s : Set Nat.Primes}
local notation "S" => supQ s
local notation "k" => ZMod p
local notation "V" => Leaf p

variable (hs : Allowed E p s) (M : Prime.Marks s)
local notation "A" => Prime.sites point M
local notation "R" => action E p hs


variable (U : ∀ q, Submodule (ZMod p) (classesAt E p q))

def withConditions : Submodule k (residualH1 E p) :=
  ⨅ q, (U q).comap (restrictAt E p q)

theorem mem_withConditions (x : residualH1 E p) :
    x ∈ withConditions E p U ↔ ∀ q, restrictAt E p q x ∈ U q :=
  Submodule.mem_iInf _

variable {μ : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  (G : Diagram (Prime.sites point M) μ (𝓝) (fun _ => 𝓝))

def realizesAt (v : s) : Prop :=
  ∀ z : placeCycles (μ.comp ((A).loc v)) (𝓝),
    z.val ∈ localImage (G.pos v) ↔ z.val ∈ precycles (U v.val)

section Equal
variable (J : Diagram (Prime.sites point M) (action E p hs) (𝓝) (fun _ => 𝓝))
  (agree : ∀ v, realizesAt E p M U J v)
  (outside : ∀ q ∉ s, U q = unramifiedAt E p q)

include agree in
theorem retained_conditions (z : cycles (R) (𝓝)) (v : s) :
    z.val ∘ (A).loc v ∈ localImage (J.pos v) ↔
      restrictAt E p v.val (inflate E p hs ((boundaries (R) (𝓝)).mkQ z)) ∈ U v.val := by
  rw [inflate_mk,restrictAt_mk,← mem_precycles,inflate_at E p hs M]
  exact agree v (restrictCycles J v z)

include agree outside in
theorem conditions_iff (y : H1 (R) (𝓝)) :
    y ∈ Sel J ↔ inflate E p hs y ∈ withConditions E p U := by
  obtain ⟨z,rfl⟩ := (boundaries (R) (𝓝)).mkQ_surjective y
  rw [← ResidualSelmerEquiv.mem_iff,mem_withConditions]
  constructor
  · intro hz q
    by_cases h : q ∈ s
    · exact (retained_conditions E p hs M U J agree z ⟨q,h⟩).mp (hz.2.2 ⟨q,h⟩)
    · rw [outside q h]
      exact (outside_iff E p _).mp (h1Equiv E p hs ((boundaries (R) (𝓝)).mkQ z)).property q h
  · exact fun h => ⟨z.property.1,z.property.2,fun v =>
      (retained_conditions E p hs M U J agree z v).mpr (h v.val)⟩

include agree outside in
theorem map_conditions :
    (Sel J).map (inflate E p hs) = withConditions E p U := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (conditions_iff E p hs M U J agree outside y).mp hy
  · intro hx
    have hi : x ∈ LinearMap.range (inflate E p hs) := by
      rw [inflate_range,outside_iff]
      intro q hq
      rw [← outside q hq]
      exact (mem_withConditions E p U x).mp hx q
    obtain ⟨y,rfl⟩ := hi
    exact ⟨y,(conditions_iff E p hs M U J agree outside y).mpr hx,rfl⟩

end Equal

def conditionsEquiv (eq : μ = (R)) (agree : ∀ v, realizesAt E p M U G v)
    (outside : ∀ q ∉ s, U q = unramifiedAt E p q) :
    GlobalSelmer G ≃ₗ[k] withConditions E p U := by
  subst μ
  exact (ResidualSelmerEquiv.equiv G).trans
    ((Submodule.equivMapOfInjective (inflate E p hs) (inflate_injective E p hs) (Sel G)).trans
      (LinearEquiv.ofEq _ _ (map_conditions E p hs M U G agree outside)))

end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.conditionsEquiv
