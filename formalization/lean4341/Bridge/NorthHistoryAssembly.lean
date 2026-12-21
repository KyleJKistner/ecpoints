import Bridge.NorthColumnAssembly

/-!
# A prescribed residual frame for the simultaneous realization

The basis may be fixed in the absolute tuple Selmer space before
constructing a switch family. The construction here is the one in
NorthColumnAssembly using Signed.signed_family at the given basis.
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

open Selmer.SwitchRing Selmer.SwitchRing.Frame ResidualRows Normalize Matrix Duality

variable (K : Coef.Model p.val p.val) [DecidableEq ι]
  {m : ℕ} (hm : 0 < m)

local notation "C" => K.C
local notation "D₀" => tateData E p D.hp D.good
local notation "P" => unramifiedPoints E D.s
local notation "G" => Signed.diagram E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet
local notation "Q" => fixedDiagram E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet m
  D.ψ D.lcψ D.fixed
local notation "Y" => computedSites E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet
  D.ψ D.lcψ D.fixed hm D.hquiet

variable {d : ℕ} (b : Module.Basis (Fin d) (ZMod p)
  (GlobalSelmer (Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet)))

structure FramedSample [Fintype D.s] where
  Δ : Matrix (Fin d) (Fin d) (Frame.B K.C m ι)
  data : Realization D K odd hm b Δ
  skew : Δᴴ = -Δ
  zero : Δ.map (Frame.ρ K.C hm ι) = 0
  all : ∀ e : ι → Fin p.val,
    let Yₑ := Δ.map (specialize (K.C.reduced_root m) e)
    Yₑᴴ = -Yₑ ∧ Yₑ.map (K.C.residue hm) = 0 ∧
      Presents E p K (specializations E p D e) m Yₑ

theorem framed_exists : letI := D.fs
    Nonempty (FramedSample E p D odd K hm b) := by
  let := D.fs
  let := tupleModule (C) (D₀).prime (P)
  let n := m
  have h : m ≤ (p.val-1)*(n+1) :=
    (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ (by omega))
  have a := Signed.signed_family E p D.hp D.good (C) K.complete D.χ D.lc D.M D.ψ n hm h
    (Q) (G) (Y) (by simp) odd
    (silent E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet D.h0) b
  obtain ⟨_,_,data₀,Δ,reprs,sk,red,all₀⟩ := a
  let witness : Realization D K odd hm b Δ :=
    ⟨n,_,_,_,_,data₀,reprs⟩
  refine ⟨⟨Δ,witness,sk,red,fun e => ?_⟩⟩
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



def framed : letI := D.fs
    FramedSample E p D odd K hm b := Classical.choice (framed_exists E p D odd K hm b)

end ECPoints.Global.NorthBridge.SwitchInput
#print axioms ECPoints.Global.NorthBridge.SwitchInput.framed_exists
#print axioms ECPoints.Global.NorthBridge.SwitchInput.framed
