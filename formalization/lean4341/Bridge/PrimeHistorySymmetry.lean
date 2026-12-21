import Bridge.PrimeHistoryRead

/-!
# Symmetry and marked conjugacy on the fixed old recording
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

open Matrix
open scoped Selmer.Pairing

variable (hs : c.Symmetric)
  (split : ∀ q : U, p.val ∣ q.val.val.val - 1)
  (primitive : ∀ q : U, c.Primitive (loc point s q.val.val (probe p q.val.val))
    (c.primitive (frobenius s q.val.val)))

include hs split primitive in
theorem corrected_symmetric : (corrected hp U c cyclo).Symmetric := by
  have herm (q : U) : (coefficient c p q.val)ᴴ = coefficient c p q.val := by
    have he : c.χ (loc point s q.val.val (probe p q.val.val)) = 1 :=
      (cyclo _).trans (by rw [trivial_at (split q) point hp,map_one])
    exact c.Z_hermitian hs he (primitive q)
  apply c.normalize_symmetric hs
  intro g
  simp only [adjustment,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    herm,star_scalar]

variable {Q : Type*} [Group Q] (ρ : GKS (supQ s) →* Q)
  (acts : ∀ g h, ρ g = ρ h → c.L g = c.L h)
  (scale : ∀ g h, ρ g = ρ h → c.χ g = c.χ h)

local notation "m" => record hp U c cyclo ρ acts scale

include hs split primitive in
theorem record_symmetric : (m).descend.Symmetric :=
  Recording.preserves_symmetry _ (corrected_symmetric hp U c cyclo hs split primitive)

theorem class_value {g : (m).Q} {h : G}
    (silent : (m).descend.Silent g)
    (same : ∃ x : (m).Q, (m).descend.χ x = 1 ∧ (m).π h = x * g * x⁻¹) :
    (corrected hp U c cyclo).value h = (m).descend.value g := by
  obtain ⟨x,hx,he⟩ := same
  rw [← (m).value h,he]
  exact (m).descend.value_class silent hx

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.corrected_symmetric
#print axioms ECPoints.Global.Prime.Excision.History.record_symmetric
#print axioms ECPoints.Global.Prime.Excision.History.class_value
