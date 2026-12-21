import Bridge.PrimeLift

/-!
# Reduction and one-digit lifting for rational cyclotomic coefficients
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open Arithmetic (Bottom supQ)
open Procyclic Selmer Selmer.Primitive ScalarRealization ArithDual
open Function Filter Topology
attribute [local instance] factInterp

variable {s : Set Nat.Primes} {p : Nat.Primes} {r : ℕ} (hp : p ∈ s)
  (e : Embeddings) (θ : ZMod (p.val ^ r) →+* ZMod p)

variable (M : Marks s)

local notation "A₀" => sites e M
local notation "H₀" => globalConditions hp
local notation "L₀" => localConditions e hp
local notation "W" => powerCharacter hp r
local notation "X" => character hp


open Primitive Boundary ContinuousFibre ScalarRealization.Compact

def digit (p : Nat.Primes) (r : ℕ) : ZMod (p.val ^ (r+1)) →+* ZMod (p.val ^ r) :=
  ZMod.castHom (pow_dvd_pow p.val (Nat.le_succ r)) _

theorem digit_power (r : ℕ) (g : GKS (supQ s)) :
    digit p r (powerCharacter hp (r+1) g) = powerCharacter hp r g := by
  induction g using QuotientGroup.induction_on with
  | _ g =>
    exact (ZMod.castHom_apply _).trans (cast_modCyc (pow_dvd_pow p.val (Nat.le_succ r)) g.val)

theorem digit_residue (hr : 0 < r) (a : ZMod (p.val ^ (r+1))) :
    residue p r hr (digit p r a) = residue p (r+1) (Nat.succ_pos _) a := by
  rw [← ZMod.natCast_zmod_val a,map_natCast,map_natCast,map_natCast]

theorem digit_kernel (a : ZMod (p.val ^ (r+1))) (h : digit p r a = 0) :
    ∃ b, a = (↑(p.val ^ r) : ZMod (p.val ^ (r+1))) * b := by
  have hz : (a.val : ZMod (p.val ^ r)) = 0 := by
    rw [← map_natCast (digit p r),ZMod.natCast_zmod_val,h]
  obtain ⟨c,hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
  exact ⟨c,by rw [← Nat.cast_mul,← hc,ZMod.natCast_zmod_val]⟩

theorem lift_through {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (f : Γ →* GKS (supQ s)) (hf : Continuous f)
    (van : Vanishing ((X).comp f) (𝓝))
    (z : MixedTrace.cycles ((W).comp f) (𝓝)) :
    ∃ a : MixedTrace.cycles ((powerCharacter hp (r+1)).comp f) (𝓝),
      ∀ g h, digit p r (a.val g h) = z.val g h := by
  let κ := residue p (r+1) (Nat.succ_pos _)
  refine lift_one (ω := (powerCharacter hp (r+1)).comp f)
    (χ := (X).comp f) (step κ) (fun g => reduce_power hp κ (Nat.succ_pos _) (f g))
    mul_nhds (fun g => hf.continuousAt (power_lc hp (r+1) (f g))) van (digit p r)
    (ZMod.castHom_surjective _) (fun g => digit_power hp r (f g)) (↑(p.val ^ r))
    ?_ ?_ digit_kernel z
  · rw [← Nat.cast_mul,← pow_succ,ZMod.natCast_self]
  · rw [map_natCast,ZMod.natCast_self]

theorem lift_local (v : s)
    (z : MixedTrace.cycles ((W).comp ((A₀).loc v)) (𝓝)) :
    ∃ a : MixedTrace.cycles ((powerCharacter hp (r+1)).comp ((A₀).loc v)) (𝓝),
      ∀ g h, digit p r (a.val g h) = z.val g h :=
  lift_through hp ((A₀).loc v) (continuous_loc e _ _) (scalar_CD ((L₀) v)
    (Curve.local_cd p v.val)) z

theorem lift_global (odd : 2 < p.val) (hs : s.Finite)
    (z : MixedTrace.cycles (W) (𝓝)) :
    ∃ a : MixedTrace.cycles (powerCharacter hp (r+1)) (𝓝),
      ∀ g h, digit p r (a.val g h) = z.val g h :=
  lift_through hp (.id _) continuous_id (scalar_CD (H₀) (bound_cd hp odd hs)) z

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.lift_local
#print axioms ECPoints.Global.Prime.lift_global
