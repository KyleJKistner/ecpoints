import Bridge.PrimeHistoryRead

/-!
# Recording bounds for the actual old columns

These definitions use one diagram on s and a finite quotient recording
the action and scalar on s. The comparison with any enlarged support t
uses only the inflation of this single choice of primitive.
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

open Selmer.ContinuousFibre
variable {s t : Set Nat.Primes} (M : Marks s) {p : Nat.Primes} (hp : p ∈ s) (odd : 2 < p.val)
  {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {μ : GKS (supQ s) →* Module.End R V}
  (C : Diagram (sites point M) μ (𝓝) (fun _ => 𝓝))
  [Algebra (ZMod p) R] {χ : GKS (supQ s) →* R}
  (cyclo : ∀ g, χ g = algebraMap (ZMod p) R (character hp g))
  [StarRing R] {f : Translation.Form R V}
  [FiniteDimensional (ZMod p) R] (D : OldContinuous.Data C f χ)
  {ι : Type*} (x : OldContinuous.Columns C ι)
  (U : Finset s)

abbrev uncorrected :=
  D.signed x (old_injective point M hp odd C cyclo) (half_spec (R := R) odd)

local notation "w" => uncorrected M hp odd C cyclo D x

abbrev oldTable := corrected hp U (w) cyclo

variable {Q : Type*} [Group Q] (ρ : GKS (supQ s) →* Q)
  (acts : ∀ g h, ρ g = ρ h → μ g = μ h)
  (scale : ∀ g h, ρ g = ρ h → χ g = χ h)

abbrev oldRecord := record hp U (w) cyclo ρ acts scale

local notation "m" => oldRecord M hp odd C cyclo D x U ρ acts scale

theorem old_lc [Fintype ι] (lc : LC₁ (𝓝) ρ) : LC₁ (𝓝) (m).π :=
  record_lc _ _ _ _ _ _ _ lc x.lc_global (D.lc_signed x _ _)

theorem old_finite [Finite Q] [Finite V] [Finite R] [Finite ι] : Finite (m).Q :=
  finite_record _ _ _ _ _ _ _

theorem old_bound [Finite Q] [Finite V] [Finite R] [Finite ι] :
    Nat.card (m).Q ≤ Nat.card Q *
      (Nat.card V ^ Nat.card ι * Nat.card R ^ (Nat.card ι * Nat.card ι)) :=
  record_degree _ _ _ _ _ _ _

theorem old_value (g : GKS (supQ s)) :
    (m).descend.value ((m).π g) = (oldTable M hp odd C cyclo D x U).value g :=
  Recording.value _ _

variable (i : s ⊆ t) {H : Type*} [Group H] (τ : GKS (supQ t) →* H)
local notation "J" => joint point M i hp odd C cyclo D x τ

theorem alignment :
    Primitive.inflate (J).descend (J).π = Primitive.inflate (w) (project i) :=
  Recording.recover _

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.old_lc
#print axioms ECPoints.Global.Prime.Excision.History.old_bound
#print axioms ECPoints.Global.Prime.Excision.History.alignment
