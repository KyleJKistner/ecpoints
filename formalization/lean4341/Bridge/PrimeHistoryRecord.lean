import Bridge.PrimeHistoryTable

/-!
# A finite, bounded-degree recording on the old support

The quotient simultaneously records any given finite action table
and the lifted columns together with their corrected cup primitive.
No cardinality factor for new primes occurs.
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

variable {R W d : Type*} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  [AddCommGroup W] [Module R W] {f : Translation.Form R W}
  (hp : p ∈ s) (U : Finset s) (c : Cochain f (GKS (supQ s)) d)
  (cyclo : ∀ g, c.χ g = algebraMap (ZMod p) R (character hp g))

local notation "G" => GKS (supQ s)

variable {Q : Type*} [Group Q] (ρ : GKS (supQ s) →* Q)
  (acts : ∀ g h, ρ g = ρ h → c.L g = c.L h)
  (scale : ∀ g h, ρ g = ρ h → c.χ g = c.χ h)

def record : Recording (corrected hp U c cyclo) Q :=
  ⟨ρ,acts,scale⟩

local notation "m" => record hp U c cyclo ρ acts scale

theorem record_lc [Fintype d] (lc : LC₁ (𝓝) ρ)
    (hx : ∀ i, LC₁ (𝓝) (fun g => c.x g i))
    (hb : ∀ i j, LC₁ (𝓝) (fun g => c.b g i j)) :
    LC₁ (𝓝) (m).π :=
  Recording.lc_π _ lc hx (corrected_lc hp U c cyclo hb)

theorem record_degree [Finite Q] [Finite W] [Finite R] [Finite d] :
    Nat.card (m).Q ≤ Nat.card Q *
      (Nat.card W ^ Nat.card d * Nat.card R ^ (Nat.card d * Nat.card d)) :=
  Recording.degree _

theorem finite_record [Finite Q] [Finite W] [Finite R] [Finite d] : Finite (m).Q :=
  Recording.finite _

theorem class_read {g h : G} (silent : c.Silent g)
    (same : ∃ x : (m).Q, (m).descend.χ x = 1 ∧ (m).π h = x * (m).π g * x⁻¹) :
    (corrected hp U c cyclo).value h = (corrected hp U c cyclo).value g := by
  obtain ⟨x,hx,he⟩ := same
  rw [← (m).value h,← (m).value g,he]
  exact (m).descend.value_class (g := (m).π g) silent hx

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.record_lc
#print axioms ECPoints.Global.Prime.Excision.History.record_degree
#print axioms ECPoints.Global.Prime.Excision.History.class_read
