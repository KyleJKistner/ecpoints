import Bridge.NorthColumnAssembly

/-!
# A single matrix for the arithmetic and all the tests

At any positive precision choose once. Every derived comparison,
direction and presentation below uses this same object.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
set_option synthInstance.maxHeartbeats 290000
namespace ECPoints.Global.NorthBridge.SwitchInput
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

open Additive Selmer.Primitive

open Selmer.SwitchRing.Frame.Arithmetic

open Selmer KummerPreimage Signed

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {ι : Type} [Fintype ι] (D : SwitchInput E p ι) (odd : 2 < p.val)
  {t : Set Nat.Primes} (ht : t ⊆ D.s)
  (χ : Additive (GKS (supQ t)) →+ Fin p.val)
  (hc : LC₁ (𝓝) (fun g => χ (ofMul g)))


open Selmer.SwitchRing Selmer.SwitchRing.Frame ResidualRows Normalize Matrix Duality

variable (K : Coef.Model p.val p.val) [DecidableEq ι]
  {m : ℕ} (hm : 0 < m) (n : ℕ) (bound : m ≤ (p.val-1)*(n+1))

local notation "C" => K.C
local notation "G" => Signed.diagram E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet
local notation "b" => Prime.basis point D.hp D.M (G) odd (Set.toFinite D.s)



local notation "I₀" => Fin (Module.finrank (ZMod p) (GlobalSelmer (G)))


structure Sample [Fintype D.s] where
  Δ : Matrix (I₀) (I₀) (Frame.B K.C m ι)
  data : Realization D K odd hm (b) Δ
  skew : Δᴴ = -Δ
  zero : Δ.map (Frame.ρ K.C hm ι) = 0
  all : ∀ e : ι → Fin p.val,
    let Yₑ := Δ.map (specialize (K.C.reduced_root m) e)
    Yₑᴴ = -Yₑ ∧ Yₑ.map (K.C.residue hm) = 0 ∧
      Presents E p K (specializations E p D e) m Yₑ

theorem has_sample : letI := D.fs
    Nonempty (Sample E p D odd K hm) := by
  let := D.fs
  obtain ⟨Δ,⟨Y⟩,sk,hz,h⟩ := realized E p D odd K hm
  exact ⟨⟨Δ,Y,sk,hz,h⟩⟩

def sample : letI := D.fs
    Sample E p D odd K hm := Classical.choice (has_sample E p D odd K hm)

end ECPoints.Global.NorthBridge.SwitchInput
#print axioms ECPoints.Global.NorthBridge.SwitchInput.sample
