import Bridge.NorthConditions

/-!
# A basis test in absolute cohomology

A prescribed cocycle on the quotient can be tested in absolute
cohomology. If it has the desired class there, add the same principal
cocycle on the quotient to obtain the exact representative.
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


namespace AbsoluteFrame

def Represents (y : North.GQ → Leaf p) (x : residualH1 E p) : Prop :=
  ∃ z : Record.Cycle E p, z.val = y ∧ (boundaries (Curve.residual E p) (𝓝)).mkQ z = x

variable {μ : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  (G : Diagram (Prime.sites point M) μ (𝓝) (fun _ => 𝓝))
  (eq : μ = action E p hs) (agree : ∀ v, realizesAt E p M U G v)
  (outside : ∀ q ∉ s, U q = unramifiedAt E p q)

local notation "e₀" => conditionsEquiv E p hs M U G eq agree outside

theorem conditions_rep (z : selmerCycles G) :
    Represents E p (z.val ∘ π s) ((e₀) (classOfGlobal G z)).val := by
  subst μ
  exact ⟨inflateCycle E p hs (ResidualSelmerEquiv.underlying G z),rfl,rfl⟩

theorem conditions_iff (b : GlobalSelmer G) (f : GKS (supQ s) → Leaf p) :
    (∃ z : selmerCycles G, z.val = f ∧ classOfGlobal G z = b) ↔
      Represents E p (f ∘ π s) ((e₀) b).val := by
  constructor
  · rintro ⟨z,rfl,rfl⟩
    exact conditions_rep E p hs M U G eq agree outside z
  rintro ⟨v,hv,ev⟩
  obtain ⟨z,rfl⟩ := (LinearMap.range (globalBoundary G)).mkQ_surjective b
  obtain ⟨w,hw,ew⟩ := conditions_rep E p hs M U G eq agree outside z
  obtain ⟨a,ha⟩ := (FibreSubgroup.class_eq v w).mp (ev.trans ew.symm)
  refine ⟨z + globalBoundary G a,?_,?_⟩
  · funext t
    obtain ⟨g,rfl⟩ := π_surjective s t
    have e := congrFun ha g
    rw [hv,hw] at e
    change Curve.residual E p g a - a = f (π s g) - z.val (π s g) at e
    change z.val (π s g) + (μ (π s g) a - a) = f (π s g)
    rw [DFunLike.congr_fun eq (π s g),action_π,e]
    abel
  · have h : classOfGlobal G (globalBoundary G a) = 0 :=
      (global_exact _ _).mpr ⟨a,rfl⟩
    rw [map_add,h,add_zero]
    rfl

end AbsoluteFrame
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.AbsoluteFrame.conditions_rep
#print axioms ECPoints.Global.NorthBridge.AbsoluteFrame.conditions_iff
