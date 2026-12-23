import MRField.Release.ScoutMarkReading
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory

/-!
# Recover the actual prime-order character from the Hecke component

Use class field theory at the same field, then take Tate coordinates.
Uniqueness lets the host's chosen character be substituted without
changing the normalization.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 6800
namespace MRScout.Orient
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.LocalCyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Function Filter Topology
open Multiplicative
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] {p ℓ : ℕ}
    [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "π" => resK K ι
local notation "R" => resCard K ι
local notation "Q" => Qpbar ℓ
local notation "V" => finPlace K ι
local notation "χ" => MonoidHom.comp (tateLine K p) (resK K ι)
local notation "C" => completionConditions (K := K) (p := p) ι
variable {n j : ℕ} [NeZero n]

omit [NumberField K] in
theorem to_digit (φ : GalChar K) (h : φ ^ p = 1) :
    ∃ (z : GK K →* Multiplicative (ZMod p)) (hz : LC₁ (𝓝) z), galCharacter z hz = φ := by
  have e (g : GK K) : φ g ^ p = 1 := by rw [← CFT.Char.pow_apply,h];rfl
  choose x hx using fun g => exists_tateChar (n := p) (z := φ g) (e g)
  let z : GK K →* Multiplicative (ZMod p) := {
    toFun g := ofAdd (x g)
    map_one' := by
      apply toAdd.injective
      change x 1 = 0
      apply injective_tateChar p
      rw [hx,map_one,AddChar.map_zero_eq_one]
    map_mul' g t := by
      apply toAdd.injective
      change x (g*t) = x g + x t
      apply injective_tateChar p
      rw [AddChar.map_add_eq_mul,hx,hx,hx,map_mul] }
  have l : LC₁ (𝓝) z := by
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp φ.locallyConstant g] with t ht
    apply toAdd.injective
    change x t = x g
    apply injective_tateChar p
    rw [hx,hx]
    exact ht
  exact ⟨z,l,CFT.Char.ext hx⟩

theorem recover (ψ : Hecke K) (h : ψ ^ p = 1) :
    ∃ (z : GK K →* Multiplicative (ZMod p)) (hz : LC₁ (𝓝) z),
      Match (galCharacter z hz) ψ := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  have he : ψ.galois ^ p = 1 :=
    (map_pow heckeEquiv.symm ψ p).symm.trans (by rw [h,map_one])
  obtain ⟨z,l,e⟩ := to_digit ψ.galois he
  exact ⟨z,l,by rw [e];exact ψ.match_galois⟩

theorem unique {y z : GK K →* Multiplicative (ZMod p)}
    {hy : LC₁ (𝓝) y} {hz : LC₁ (𝓝) z} {ψ : Hecke K}
    (a : Match (galCharacter y hy) ψ) (b : Match (galCharacter z hz) ψ) : y = z := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  exact MonoidHom.ext (fun g => toAdd.injective (injective_tateChar p
    (DFunLike.congr_fun (a.unique_left b) g)))

end MRScout.Orient
#print axioms MRScout.Orient.to_digit
#print axioms MRScout.Orient.recover
#print axioms MRScout.Orient.unique
