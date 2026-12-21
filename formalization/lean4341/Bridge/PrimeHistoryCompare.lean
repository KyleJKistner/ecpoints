import Bridge.PrimeHistoryPacket
import Bridge.PrimeHistoryInflate
import Bridge.PrimeWeightMatrix

/-!
# The old normalized cochain is independent of the recording field

Only the signed old cochain and old support appear on the right.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 270000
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

open Selmer.KummerAction Selmer.OldPrimes
variable (hp : p ∈ s) {Γ : Type} [Group Γ] {π : GKS (supQ s) →* Γ}
  {M : Marks s} {U : Finset s} (P : Packet π p M U)
  {R W d : Type*} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  [AddCommGroup W] [Module R W] {f : Translation.Form R W}
  {c : Cochain f Γ d} (eqχ : c.χ = P.roots.cyclo P.model.action (algebraMap (ZMod p) R))

open DualNumber TrivSqZeroExt Selmer.ProjectiveTables
open scoped Selmer.Pairing

omit [Algebra (ZMod p) R] in
theorem symmetrize_eq {y : R} (hy : y+y=1) (hs : c.Symmetric) :
    c.symmetrize hy = c := by
  apply ext_cochain
  · rfl
  · rfl
  · rfl
  funext g
  ext i j
  change y * (c.b g i j + star (c.b g j i) - f.pair (c.x g i) (c.x g j)) = _
  rw [hs g,← add_assoc,add_sub_cancel_right,mul_add,← add_mul,hy,one_mul]

variable [Finite Γ]
local notation "A" => quotientSites point M π
local notation "K" => KummerAction.Family.kummer
  (KummerAction.Places.family (Packet.places P point)) (algebraMap (ZMod p) R) eqχ
local notation "u" => fun v => Cochain.primitive c (Sites.σ (A) v)

variable (odd : (2 : ZMod p) ≠ 0)
  (hs : c.Symmetric) (data : OldData (quotientSites point M π) U c
    (fun v => c.primitive ((quotientSites point M π).σ v)))

local notation "b₁" => Weight.normalized (Packet.places P point) eqχ odd

include hs data hp in
theorem normalized_b (g : GKS (supQ s)) :
    (b₁).b (π g) = c.b (π g) - adjustment hp U (Primitive.inflate c π) g := by
  let y := (JetRing.half (ZMod p) R).fst
  have hy : y+y = 1 := congrArg (fun a : R[ε] => a.fst) (JetRing.half_spec R odd)
  let z := c.symmetrize hy
  have e : z = c := symmetrize_eq hy hs
  have e' : (K).coeff z (u) = (K).coeff c (u) := by
    funext v
    exact congrArg (fun a : Cochain f Γ d => a.Z ((A).loc v.val ((K).τ v)) ((u) v.val)) e
  change z.b _ - (K).correction ((K).coeff z (u)) _ = _
  rw [e',e]
  exact congrArg (c.b (π g) - ·) (read_adjustment hp P eqχ data g).symm

variable {V : Finset t} (i : t ⊆ s) (ht : p ∈ t)
  (old_set : V.map (old i) = U)
  (z : Cochain f (GKS (supQ t)) d)
  (cyclo : ∀ g, z.χ g = algebraMap (ZMod p) R (character ht g))
  (align : Primitive.inflate c π = Primitive.inflate z (project i))

include hs data old_set align in
theorem compatible :
    Primitive.inflate (b₁) π = Primitive.inflate (corrected ht V z cyclo) (project i) := by
  have L := congrArg Cochain.L align
  have mult := congrArg Cochain.χ align
  have cols := congrArg Cochain.x align
  apply ext_cochain
  · exact L
  · exact mult
  · exact cols
  funext g
  refine (normalized_b (i ht) P eqχ odd hs data g).trans ?_
  change (Primitive.inflate c π).b g - _ = z.b (project i g) -
    adjustment ht V z (project i g)
  rw [align,adjustment_project ht V z i old_set]
  rfl

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.normalized_b
#print axioms ECPoints.Global.Prime.Excision.History.compatible
