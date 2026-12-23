import MRField.Release.ScoutHostCup
import MRField.Probe

/-!
# Project a common pointing and test only at the observed row

For an unramified projection the right-coset condition is automatic.
The cyclic test can be made at the observed group element itself.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
namespace MRScout.Orientation
open MRField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter Topology Function
open scoped Classical
open MRScout.Orient
open MRField.Auxiliary Local Place Finset IntermediateField MRField.Frobenius
open MRField.Ray MRField.Primes Prime.PIT
open MRField.Primes.Cells MRField.Sites MRField.Euler MRField.Symbols
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {n : ℕ} [NeZero n] {r : Nat.Primes} {h : K ≤ L}
  {p : ℕ} [Fact p.Prime]
  {v : FinPlace K} {A : Type} {s : Setup h n} {c : Atom K n → A}
  {U X : ℝ} {i j : ℕ} {I : Type} [Fintype I]
  {t : I → FinPlace K} {α : I → Kˣ}
  {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {R : Finset Nat.Primes} {ρ : GK L →* G}

open ECPoints.Global ECPoints.Global.Cyclic ECPoints.Global.Procyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Multiplicative
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {hd : n ∣ N} {z : G} {ψ : Hecke K}
    (S : Selection s ρ hd p v ψ z ℓ)
local notation "H" => localGal K (Selection.point S)
local notation "π" => resK K (Selection.point S)
local notation "χ" => MonoidHom.comp (tateLine K p) (resK K (Selection.point S))
local notation "Q" => MonoidHom.comp ρ (upstairs K (Selection.point S) (Selection.full S))

namespace Selection
omit [Fintype G] in
theorem powers (f : G → ZMod p) (h : OnPowers f z)
    (e : ∀ x : G, x^N = 1) : OnPowers f (ρ S.τ) := by
  have eq : z ^ (S.power⁻¹).val.val = ρ S.τ := by
    exact (congrArg (fun y => y ^ (S.power⁻¹).val.val) S.rotated.symm).trans
      (unrotate S.power (e _))
  rw [← eq]
  intro a b
  rw [← pow_mul,← pow_mul,← pow_mul,mul_add,h]

def project {D : Type} [Group D] (φ : G →* D) :
    Selection s (φ.comp ρ) hd p v ψ (φ z) ℓ where
  point := S.point
  place := S.place
  full := S.full
  single := S.single
  agree := S.agree
  τ := S.τ
  power := S.power
  signed := S.signed
  lift := S.lift
  geo := S.geo
  above := S.above
  rotated := by rw [MonoidHom.comp_apply,← map_pow,S.rotated]

omit [Fintype G] [Fact p.Prime] [NeZero N] in
theorem quiet (f : G → ZMod p) (hq : Sites.Quiet ρ R)
    (out : (⟨ℓ, Fact.out⟩ : Nat.Primes) ∉ R) : OnInertia Q f := by
  intro g u hu
  have e : Q u = 1 := hq ⟨ℓ, Fact.out⟩ out S.point
    (Subgroup.inclusion (show localGal K S.point ≤ localGal L S.point by
      rw [S.full];exact le_top) u) hu
  rw [map_mul,e,mul_one]

end Selection
end MRScout.Orientation
#print axioms MRScout.Orientation.Selection.powers
#print axioms MRScout.Orientation.Selection.project
#print axioms MRScout.Orientation.Selection.quiet

