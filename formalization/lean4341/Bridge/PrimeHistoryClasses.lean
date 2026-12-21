import Bridge.PrimeHistorySymmetry

/-!
# Conjugacy with marked weights on the old finite quotient

Arithmetic marks compare by the inverse cyclotomic scalar of the
conjugator. No lift of the scalar to the coefficient ring is needed
beyond the canonical prime-field algebra map.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.History
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}

open Selmer.Bar Selmer.Frobenius
open ECPoints.Global.NorthBridge
open ECPoints.Global.Prime.Excision.Marked Marked.FieldModel

open Matrix
open scoped Selmer.Pairing
variable {R W d Q : Type*} [CommRing R] [StarRing R]
  [AddCommGroup W] [Module R W] {f : Translation.Form R W}
  {b : Cochain f (GKS (supQ s)) d} [Group Q] (m : Recording b Q)
  [Algebra (ZMod p) R] {g : m.Q} {q : Nat.Primes} {a : (ZMod p)ˣ}

def Matches (q : Nat.Primes) (a : (ZMod p)ˣ) (g : m.Q) : Prop :=
  ∃ x : m.Q, m.π (frobenius s q) = x * g * x⁻¹ ∧
    algebraMap (ZMod p) R a.val * m.descend.χ x = 1

theorem match_one (p : Nat.Primes) [Algebra (ZMod p) R]
    (same : ∃ x : m.Q, m.descend.χ x = 1 ∧ m.π (frobenius s q) = x * g * x⁻¹) :
    Matches m q (1 : (ZMod p)ˣ) g := by
  obtain ⟨x,hx,he⟩ := same
  exact ⟨x,he,by rw [Units.val_one,map_one,hx,mul_one]⟩

theorem match_exists (hp : p ∈ s)
    (cyclo : ∀ v, b.χ v = algebraMap (ZMod p) R (character hp v))
    (same : ∃ x : m.Q, m.π (frobenius s q) = x * g * x⁻¹) :
    ∃ a : (ZMod p)ˣ, Matches m q a g := by
  obtain ⟨x,hx⟩ := same
  obtain ⟨v,rfl⟩ := m.onto x
  refine ⟨(character hp).toHomUnits v⁻¹,_,hx,?_⟩
  change algebraMap (ZMod p) R (character hp v⁻¹) * b.χ v = _
  rw [cyclo,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one]

theorem value_of_match (hg : m.descend.Silent g) (ha : Matches m q a g) :
    algebraMap (ZMod p) R a.val • b.value (frobenius s q) = m.descend.value g := by
  obtain ⟨x,he,hx⟩ := ha
  rw [← m.value (frobenius s q),he,m.descend.value_conj hg,← mul_smul,hx,one_smul]

theorem difference_of_matches {g₀ g₁ : m.Q} {q₀ q₁ : Nat.Primes}
    {a₀ a₁ : (ZMod p)ˣ} (hg₀ : m.descend.Silent g₀) (hg₁ : m.descend.Silent g₁)
    (left : Matches m q₀ a₀ g₀) (right : Matches m q₁ a₁ g₁) :
    difference p b q₀ q₁ a₀ a₁ = (m.descend.value g₁ - m.descend.value g₀)ᵀ := by
  rw [difference,value_of_match m hg₁ right,value_of_match m hg₀ left]

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.match_exists
#print axioms ECPoints.Global.Prime.Excision.History.difference_of_matches
