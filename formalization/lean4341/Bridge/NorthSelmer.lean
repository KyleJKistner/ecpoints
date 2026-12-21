import Bridge.NorthCohomology

/-!
# From the retained Selmer quotient to the all-places point conditions

Inflation identifies the quotient defined on the restricted Galois group
with classes satisfying the actual geometric Kummer conditions everywhere.
Outside the retained set only the equality of Kummer and unramified
conditions is needed. At retained primes the conditions include those
at p and bad reduction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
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

local notation "Γ" => GKS (supQ s)
local notation "G" => diagram E p hs M
local notation "D" => Curve.residual E p
local notation "Z" => cycles (action E p hs) (𝓝)
local notation "H" => H1 (action E p hs) (𝓝)

open SAV

def rowEquiv : PlaceH1 (R) (𝓝) ≃ₗ[k] unramifiedOutside E p s :=
  (ECPoints.Local.Unramified.archiveEquiv (R)).trans (h1Equiv E p hs)

def forget : selmerCycles (G) →ₗ[k] (Z) :=
  Submodule.inclusion (fun _ h => ⟨h.1,h.2.1⟩)

def forgetH : GlobalSelmer (G) →ₗ[k] (H) :=
  (LinearMap.range (globalBoundary (G))).liftQ
    ((boundaries (R) (𝓝)).mkQ ∘ₗ forget E p hs M) (by
      rintro _ ⟨w,rfl⟩
      exact (class_zero _).mpr ⟨w,rfl⟩)

lemma forgetH_apply (z : selmerCycles (G)) :
    forgetH E p hs M (classOfGlobal (G) z) = (boundaries (R) (𝓝)).mkQ (forget E p hs M z) := rfl

theorem forgetH_injective : Injective (forgetH E p hs M) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨z,rfl⟩ := (LinearMap.range (globalBoundary (G))).mkQ_surjective x
  exact fun hx => (global_exact (G) z).mpr ((class_zero (forget E p hs M z)).mp hx)

def toAbsolute : GlobalSelmer (G) →ₗ[k] residualH1 E p :=
  (inflate E p hs).comp (forgetH E p hs M)

theorem toAbsolute_injective : Injective (toAbsolute E p hs M) :=
  (inflate_injective E p hs).comp (forgetH_injective E p hs M)

variable (outside : ∀ q ∉ s, kummerSpace E p q = unramifiedAt E p q)
include outside

theorem toAbsolute_range : LinearMap.range (toAbsolute E p hs M) = residualSel E p := by
  ext x
  rw [mem_residualSel]
  constructor
  · rintro ⟨y,rfl⟩ q
    by_cases hq : q ∈ s
    · obtain ⟨z,rfl⟩ := (LinearMap.range (globalBoundary (G))).mkQ_surjective y
      exact (selmer_iff E p hs M (forget E p hs M z)).mp z.property q hq
    · rw [outside q hq]
      exact (outside_iff E p _).mp
        (h1Equiv E p hs (forgetH E p hs M y)).property q hq
  · intro hx
    have hi : x ∈ LinearMap.range (inflate E p hs) := by
      rw [inflate_range,outside_iff]
      intro q hq
      rw [← outside q hq]
      exact hx q
    obtain ⟨y,hy⟩ := hi
    obtain ⟨z,rfl⟩ := (boundaries (R) (𝓝)).mkQ_surjective y
    have hz : z.val ∈ selmerCycles (G) := by
      rw [selmer_iff]
      intro q _
      rw [hy]
      exact hx q
    exact ⟨classOfGlobal (G) ⟨z.val,hz⟩,hy⟩


def selmerEquiv : GlobalSelmer (G) ≃ₗ[k] residualSel E p :=
  (LinearEquiv.ofInjective (toAbsolute E p hs M) (toAbsolute_injective E p hs M)).trans
    (LinearEquiv.ofEq _ _ (toAbsolute_range E p hs M outside))

theorem selmerEquiv_val (x : GlobalSelmer (G)) :
    (selmerEquiv E p hs M outside x).val = toAbsolute E p hs M x := rfl

def archiveEquiv (odd : 3 ≤ p.val) : GlobalSelmer (G) ≃+ (variety E).Sel ℚ p.val :=
  (selmerEquiv E p hs M outside).toAddEquiv.trans (archiveSelmer E p odd)

theorem selmer_card (odd : 3 ≤ p.val) :
    Nat.card (GlobalSelmer (G)) =
      Nat.card (FG.Q ((variety E).Point ℚ) p.val) *
      Nat.card (FG.mult ((variety E).Sha ℚ) p.val).ker :=
  (Nat.card_congr (selmerEquiv E p hs M outside).toEquiv).trans (residual_card E p odd)

omit outside

theorem outside_good (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q) :
    ∀ q ∉ s, kummerSpace E p q = unramifiedAt E p q :=
  fun q hq => kummer_eq_unramified E p q (fun e => hq (e ▸ hp)) (good q hq)

end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.selmerEquiv
#print axioms ECPoints.Global.NorthBridge.archiveEquiv
#print axioms ECPoints.Global.NorthBridge.selmer_card
