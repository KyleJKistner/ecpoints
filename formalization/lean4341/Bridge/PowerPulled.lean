import Bridge.PowerAction

/-!
# Local constancy of the whole prime-power family
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace ECPoints.Global.NorthBridge.Higher
open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open OAI.NumberTheory.RankCircuits.XL
open Selmer Selmer.Primitive
open Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology
open scoped Classical Fin.CommRing

variable (p : Nat.Primes) (a : ℕ) {s : Set Nat.Primes}
  (χ : Additive (GKS (supQ s)) →+ Fin (p.val ^ (a+1)))
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))
  {ι : Type} [Fintype ι]
  (ψ : ι → Additive (GKS (supQ s)) →+ Fin (p.val^(a+1)))
  (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
  (e : ι → Fin (p.val^(a+1)))

include lc lcψ in
theorem pulled_lc : LC₁ (𝓝) (fun g => pulled p a χ ψ e (.ofMul g)) := by
  intro g
  apply ((π_continuous s).tendsto g).eventually
    (p := fun y => total χ ψ e (.ofMul y) = total χ ψ e (.ofMul (π s g)))
  have h : ∀ᶠ y in 𝓝 (π s g), ∀ i, ψ i (.ofMul y) = ψ i (.ofMul (π s g)) :=
    eventually_all.mpr (fun i => lcψ i _)
  filter_upwards [h,lc (π s g)] with y hy he
  rw [total_apply,total_apply,he]
  exact congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => congrArg (e i * ·) (hy i)))

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.pulled_lc
