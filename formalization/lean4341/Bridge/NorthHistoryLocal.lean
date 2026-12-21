import Bridge.NorthPrefixAction
import Bridge.PrimeHistoryTransfer

/-!
# The old residual image is the intrinsic local condition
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


open ECPoints.Global.Prime ECPoints.Global.Prime.Excision ECPoints.PadicChart
namespace AbsoluteFrame
section Unpull
variable {Λ Γ Δ W k : Type*} [Group Λ] [Group Γ] [Group Δ] [Field k]
  [AddCommGroup W] [Module k W] {μ : Γ →* Module.End k W}
  {N : Δ → Filter Δ} {l : Δ →* Γ} {r : Δ →* Λ} {π : Λ →* Γ}

private theorem unpull_test (h : π.comp r = l) (P : Positive ((μ.comp π).comp r) N)
    (U : (Δ → W) → Prop)
    (match₀ : ∀ z : placeCycles ((μ.comp π).comp r) N, z.val ∈ localImage P ↔ U z.val) :
    ∀ z : placeCycles (μ.comp l) N, z.val ∈ localImage (unpull h P) ↔ U z.val := by
  subst l
  exact match₀

end Unpull

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {s t : Set Nat.Primes}
  (M : Prime.Marks s) (L : Prime.Marks t)
  (i : s ⊆ t) (U : ∀ q, Submodule (ZMod p) (classesAt E p q))
  {μ : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  {ν : GKS (supQ t) →* Module.End (ZMod p) (Leaf p)}
  (G : Diagram (Prime.sites point L) ν (𝓝) (fun _ => 𝓝))
  (act : ν = μ.comp (project i))

theorem restrict_test (agree : ∀ v, realizesAt E p L U G v) (v : s) :
    realizesAt E p M U (restrict point M L i G act) v := by
  subst ν
  exact unpull_test (μ := μ) (project_loc point i v.val) (G.pos (old i v))
    (fun z => z ∈ precycles (U v.val)) (agree (old i v))

def tests (α : Additive North.GQ →+ Fin p.val) (q : Nat.Primes) :
    Submodule (ZMod p) (classesAt E p q) :=
  Twist.space E p q (α.comp (MonoidHom.toAdditive (North.loc q)))

theorem local_eq (χ : Additive (GKS (supQ s)) →+ Fin p.val)
    {α : Additive North.GQ →+ Fin p.val} (hα : Signed.absolute p χ = α) :
    Signed.localTest E p χ = tests E p α := by
  subst α
  funext q
  unfold Signed.localTest tests
  congr 1
  apply AddMonoidHom.ext
  intro j
  exact congrArg (fun g => χ (.ofMul g)) (loc_square s q j.toMul).symm

end AbsoluteFrame
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.AbsoluteFrame.restrict_test
#print axioms ECPoints.Global.NorthBridge.AbsoluteFrame.local_eq
