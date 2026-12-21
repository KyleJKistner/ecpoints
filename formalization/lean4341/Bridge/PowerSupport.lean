import Bridge.PowerPulled
import Bridge.NorthAny

/-!
# Factoring arbitrary finite families through one unramified-outside-S group

Continuity supplies a finite exceptional set. Any larger support works
for the entire family, including its original local restrictions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

open Additive Selmer.Primitive

open Selmer.SwitchRing.Frame.Arithmetic

open Selmer KummerPreimage Signed

open ResidualRows SwitchInput Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix Duality
namespace Higher

variable (p : Nat.Primes) (a : ℕ)
local notation "N" => p.val ^ (a+1)
variable (ξ : Additive North.GQ →+ Fin (p.val ^ (a+1)))

def Factors (s : Set Nat.Primes) : Prop :=
  ∃ χ : Additive (GKS (supQ s)) →+ Fin (N),
    LC₁ (𝓝) (fun g => χ (ofMul g)) ∧
    χ.comp (MonoidHom.toAdditive (π s)) = ξ

theorem factors_many {ι : Type} [Finite ι]
    (θ : ι → Additive North.GQ →+ Fin (p.val ^ (a+1)))
    (hc : ∀ i, LC₁ (𝓝) (fun g => θ i (ofMul g))) :
    ∃ u : Set Nat.Primes, u.Finite ∧
      ∀ s : Set Nat.Primes, u ⊆ s → ∀ i, Factors p a (θ i) s := by
  let r : ι → North.GQ →* Multiplicative (Fin (N)) :=
    fun i => MonoidHom.toAdditiveLeft.symm (θ i)
  have hr (i) : IsLocallyConstant (r i) := (IsLocallyConstant.iff_eventually_eq _).mpr (hc i)
  let u := {q | ¬ ∀ i, ∀ j ∈ North.inertia q, (r i) (North.loc q j) = 1}
  have hf : u.Finite :=
    eventually_cofinite.mp (eventually_all.mpr fun i => unramified_eventually (r i) (hr i))
  refine ⟨u,hf,?_⟩
  intro s sub i
  have hu : Unramified s (r i) := by
    intro q hq
    exact (show ∀ l, ∀ j ∈ North.inertia q, (r l) (North.loc q j) = 1 from
      by_contra fun h => hq (sub h)) i
  let χ := MonoidHom.toAdditiveLeft (factor (r i) (hr i) hu)
  exact ⟨χ,(IsLocallyConstant.iff_eventually_eq _).mp (factor_lc (r i) (hr i) hu),
    AddMonoidHom.ext fun g => factor_π (r i) (hr i) hu g.toMul⟩

theorem factors_loc {s : Set Nat.Primes}
    (χ : Additive (GKS (supQ s)) →+ Fin (p.val ^ (a+1)))
    (h : χ.comp (MonoidHom.toAdditive (π s)) = ξ)
    (q : Nat.Primes) (g : North.GLoc q) :
    χ (ofMul (Prime.loc point s q g)) = ξ (ofMul (North.loc q g)) := by
  rw [← h]
  exact congrArg (fun z => χ (ofMul z)) (loc_square s q g).symm

variable {ι : Type} [Fintype ι]
  (θ : ι → Additive North.GQ →+ Fin (p.val ^ (a+1)))

theorem supported (hc : LC₁ (𝓝) (fun g => ξ (ofMul g)))
    (ht : ∀ i, LC₁ (𝓝) (fun g => θ i (ofMul g))) :
    ∃ u : Set Nat.Primes, u.Finite ∧ ∀ s, u ⊆ s →
      Factors p a ξ s ∧ ∀ i, Factors p a (θ i) s := by
  let f : Option ι → Additive North.GQ →+ Fin (N) := fun i => i.elim ξ θ
  have h (i : Option ι) : LC₁ (𝓝) (fun g => f i (ofMul g)) := by
    cases i with
    | none => exact hc
    | some j => exact ht j
  obtain ⟨u,hu,hs⟩ := factors_many p a f h
  exact ⟨u,hu,fun s hsub => ⟨hs s hsub none,fun i => hs s hsub (some i)⟩⟩

end Higher
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.Higher.supported
