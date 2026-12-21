import Bridge.NorthJoint

/-!
# Simultaneous finite certificates for the infinite Selmer groups

All exponent tests at a given precision use one and the same matrix.
The determinant condition is sufficient and the cokernel test is exact.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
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
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (α : Additive North.GQ →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => α (ofMul g)))
  {u : Set Nat.Primes} (hu : u.Finite)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (odd : 2 < p.val)
local notation "K" => Coef.prime p.val
local notation "rank₀" => Module.finrank (ZMod p) (tupleSel E p α)


variable (β : (ι → Fin p.val) → Additive North.GQ →+ Fin p.val)
  (h : Joint E p α β)

local notation "C" => Coef.Model.C (Coef.prime p.val)

/-- The absolute tuple Selmer group is killed by π^r. -/
def Bounded (r : ℕ) : Prop :=
  letI := absoluteModule E p (C)
  ∀ a : absoluteSel E p α, (C).π ^ r • a = 0

include h in
theorem certificates (m : ℕ) (hm : 0 < m) :
    ∃ Δ : Matrix (Fin (rank₀)) (Fin (rank₀)) (Frame.B (C) m ι),
      Δᴴ = -Δ ∧ Δ.map (Frame.ρ (C) hm ι) = 0 ∧ ∀ e : ι → Fin p.val,
      let Yₑ := Δ.map (specialize ((C).reduced_root m) e)
      Yₑᴴ = -Yₑ ∧ Yₑ.map ((C).residue hm) = 0 ∧
      Presents E p (K) (β e) m Yₑ ∧
      (Yₑ.det ≠ 0 → Bounded E p (β e) (m-1)) ∧
      (∀ r < m, (∀ y : Coker Yₑ, (C).fJ m ((C).π ^ r) • y = 0) ↔ Bounded E p (β e) r) := by
  obtain ⟨Δ,sk,red,spec⟩ := h.2.2 m hm
  exact ⟨Δ,sk,red,fun e => ⟨(spec e).1,(spec e).2.1,(spec e).2.2,
    det_nonzero E p (K) (β e) _ (spec e).2.2 hm,
    fun _ lt => Signed.exponent E p (K) (β e) _ (spec e).2.2 lt⟩⟩

include h in
theorem zero_of_empty (h₀ : (rank₀) = 0) (e : ι → Fin p.val) :
    Bounded E p (β e) 0 := by
  obtain ⟨Δ,_,_,spec⟩ := certificates E p α β h 1 one_pos
  have : IsEmpty (Fin (rank₀)) := ⟨fun a => by have := a.isLt; omega⟩
  have : Nontrivial ((C).R 1) := ((C).residue one_pos).domain_nontrivial
  apply (spec e).2.2.2.1
  rw [Matrix.det_isEmpty]
  exact one_ne_zero

end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.certificates
#print axioms ECPoints.Global.NorthBridge.zero_of_empty
