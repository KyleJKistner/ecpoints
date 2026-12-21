import Bridge.CyclicFirstTransport

/-!
# Common presentations for the canonical geometric first layer

Specialization at zero also constructs a minimal presentation for
every individual continuous character, with its original local data.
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
namespace First
open ECPoints.RelativeTwist.Prime

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (α : Additive North.GQ →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => α (ofMul g))) (odd : 3 ≤ p.val)
  {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "d₀" => Module.finrank (ZMod p) (tupleSel E p α)
local notation "G" => Switches ι p.val
local notation "T" => Coef.first p.val
local notation "N" => p.val ^ (0+1)

def SignedFamily (K : Coef.Model p.val p.val)
    (β : (ι → Fin p.val) → Additive North.GQ →+ Fin p.val) (d : ℕ) : Prop :=
  ∃ Δ : Matrix (Fin d) (Fin d) (GroupRing K.A (G)), Δᴴ = -Δ ∧
    Δ.map (Selmer.SwitchRing.residue (G) K.C.ρ) = 0 ∧
    ∀ e : ι → Fin p.val,
      let Y := Δ.map (specialize K.C.root e)
      Yᴴ = -Y ∧ (∀ i j, K.C.π ∣ Y i j) ∧ Original p E (β e) K Y

variable (B : Pairs E p (PrimeSwitch.retained p α E) ι) (i : ι)
local notation "β₀" => PrimeSwitch.changed α B

include lc odd i in
theorem regraded : SignedFamily E p (T) (β₀) (d₀) := by
  rw [Coef.first_eq]
  exact integral_switches E p α lc odd B i

include lc i in
theorem primitive_family :
    ∃ Δ : Matrix (Fin (d₀)) (Fin (d₀)) (GroupRing (Coef.first p.val).A (G)), Δᴴ = -Δ ∧
      Δ.map (Selmer.SwitchRing.residue (G) (Coef.first p.val).C.ρ) = 0 ∧
      ∀ e : ι → Fin p.val,
        let Y := Δ.map (specialize (Coef.first p.val).C.root e)
        Yᴴ = -Y ∧ (∀ i j, (Coef.first p.val).C.π ∣ Y i j) ∧
        Realized p E (T) odd (raise p ((β₀) e)) Y := by
  obtain ⟨Δ,sk,red,all⟩ := regraded E p α lc odd B i
  refine ⟨Δ,sk,red,fun e => ?_⟩
  obtain ⟨u,v,h⟩ := all e
  exact ⟨u,v,realized p E _ _ odd _ h⟩

include lc odd in
theorem original (hi : (Curve.residual E p).IsIrreducible) :
    ∃ Y : Matrix (Fin (d₀)) (Fin (d₀)) (Coef.first p.val).A,
      Yᴴ = -Y ∧ (∀ i j, (Coef.first p.val).C.π ∣ Y i j) ∧ Original p E α (T) Y := by
  obtain ⟨P,_⟩ := Pairs.choose_zero E p (PrimeSwitch.retained_finite p α lc E) Set.finite_empty
    odd hi 1 one_pos (fun _ : Fin 1 => 1) (fun _ => 1)
  obtain ⟨_,_,_,all⟩ := regraded E p α lc odd P 0
  have h := all 0
  have eq : PrimeSwitch.changed α P 0 = α := by
    apply AddMonoidHom.ext
    intro x
    change PrimeSwitch.changed α P 0 (ofMul x.toMul) = α (ofMul x.toMul)
    rw [PrimeSwitch.changed_apply α P 0 x.toMul]
    simp
  rw [eq] at h
  exact ⟨_,h⟩

variable (ξ : Additive North.GQ →+ Fin (p.val ^ (0+1)))
local notation "A" => AddMonoidHom.comp (AddEquiv.toAddMonoidHom (collapse p)) ξ
local notation "r₀" => Module.finrank (ZMod p) (tupleSel E p (A))

theorem original_primitive (hc : LC₁ (𝓝) (fun g => ξ (ofMul g)))
    (hi : (Curve.residual E p).IsIrreducible) :
    ∃ Y : Matrix (Fin (r₀)) (Fin (r₀)) (Coef.first p.val).A,
      Yᴴ = -Y ∧ (∀ i j, (Coef.first p.val).C.π ∣ Y i j) ∧
      Realized p E (T) odd ξ Y := by
  have h : LC₁ (𝓝) (fun g => (A) (ofMul g)) :=
    fun g => (hc g).mono fun _ e => congrArg (collapse p) e
  obtain ⟨Y,sk,red,r⟩ := original E p (A) h odd hi
  exact ⟨Y,sk,red,realized_reindex p E _ odd ξ Y r⟩

end First
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.First.primitive_family
#print axioms ECPoints.Global.NorthBridge.First.original_primitive
