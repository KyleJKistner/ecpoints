import Bridge.NorthMatrices
import Bridge.NorthPrefixTest

/-!
# The simultaneous presentation retains its mixed realization

This is the construction in NorthMatrices, now retaining the
cochain-level witness for the very same matrix and residual basis.
No new choice of contracting model is made at a test place.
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
local notation "D₀" => tateData E p D.hp D.good
local notation "P" => unramifiedPoints E D.s
local notation "H" => Signed.data E p D.hp D.good (C) K.complete D.χ D.lc
local notation "U" => tupleModel (C) (TateData.prime (D₀)) (P)
local notation "u" => Signed.frame E p D.hp D.good (C) K.complete D.χ D.lc
local notation "A" => Signed.matrix E p D.hp D.good (C) K.complete D.χ
local notation "ρ₀" => Signed.act E p D.hp D.good (C) K.complete D.χ D.lc
local notation "d" => Signed.multiplier E p D.hp D.good (C) K.complete
local notation "G" => Signed.diagram E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet
local notation "Q" => fixedDiagram E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet m
  D.ψ D.lcψ D.fixed
local notation "Y" => computedSites E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet
  D.ψ D.lcψ D.fixed hm D.hquiet
local notation "b" => Prime.basis point D.hp D.M (G) odd (Set.toFinite D.s)



local notation "r₀" => Module.finrank (ZMod p) (GlobalSelmer (G))
local notation "I₀" => Fin (Module.finrank (ZMod p) (GlobalSelmer (G)))

def RealizedMatrices : Prop :=
  letI := D.fs
  ∃ Δ : Matrix (I₀) (I₀) (Frame.B K.C m ι),
    Nonempty (Realization D K odd hm (b) Δ) ∧
    Δᴴ = -Δ ∧ Δ.map (Frame.ρ K.C hm ι) = 0 ∧
    ∀ e : ι → Fin p.val,
      let Yₑ := Δ.map (specialize (K.C.reduced_root m) e)
      Yₑᴴ = -Yₑ ∧ Yₑ.map (K.C.residue hm) = 0 ∧
        Presents E p K (specializations E p D e) m Yₑ

include bound in
theorem realization_of_assembly (a : Presentation E p D odd K hm n bound) :
    RealizedMatrices E p D odd K hm := by
  let := D.fs
  let := tupleModule (C) (D₀).prime (P)
  obtain ⟨_,_,data₀,Δ,reprs,sk,red,all₀⟩ := a
  let witness : Realization D K odd hm (b) Δ :=
    ⟨n,_,_,_,_,data₀,reprs⟩
  refine ⟨Δ,⟨witness⟩,sk,red,fun e => ?_⟩
  obtain ⟨_,comp,_,⟨iso⟩⟩ := all₀ e
  let Yₑ := Δ.map (specialize ((C).reduced_root m) e)
  refine ⟨map_skew p K Δ sk e,?_,?_⟩
  · change Yₑ.map ((C).residue hm) = 0
    calc
      _ = Δ.map (((C).residue hm).comp (specialize ((C).reduced_root m) e)) := rfl
      _ = 0 := by rw [comp,red]
  · let := absoluteModule E p (C)
    let α := specializations E p D e
    let Z := absoluteSelWith E p (C) α
    let := Characters.contragredient p.val K.A Z
    let _ : Module K.A (Coker Yₑ) := Module.compHom (Coker Yₑ) ((C).fJ m)
    have mid := Signed.dualEquiv E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet
      D.ψ D.lcψ D.fixed hm D.hquiet e odd (Pruefer p.val) ((C).π ^ m)
    exact ⟨(iso.trans mid).trans (Characters.finiteDualEquiv p.val K.A Z ((C).π ^ m))⟩


theorem realized : RealizedMatrices E p D odd K hm := by
  have h : m ≤ (p.val-1)*(m+1) :=
    (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ (by omega))
  exact realization_of_assembly E p D odd K hm m h (assemble E p D odd K hm m h)

end ECPoints.Global.NorthBridge.SwitchInput

#print axioms ECPoints.Global.NorthBridge.SwitchInput.realization_of_assembly
#print axioms ECPoints.Global.NorthBridge.SwitchInput.realized
