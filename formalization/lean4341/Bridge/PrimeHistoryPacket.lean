import Bridge.PrimeHistoryTable

/-!
# Compatibility of old Kummer coordinates with arbitrary finite packets

The old probes compare the uniquely determined correction constants
even when a new support uses a different recording field.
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

open Selmer.KummerAction Selmer.OldPrimes
variable (hp : p ∈ s) {Γ : Type} [Group Γ] {π : GKS (supQ s) →* Γ}
  {M : Marks s} {U : Finset s} (P : Packet π p M U)
  {R W d : Type*} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  [AddCommGroup W] [Module R W] {f : Translation.Form R W}
  {c : Cochain f Γ d} (eqχ : c.χ = P.roots.cyclo P.model.action (algebraMap (ZMod p) R))

theorem exponent (v : U) (g : GKS (supQ s)) :
    (P.primeRoot v.val (Or.inl v.property)).exponent P.model.action (π g) = κ hp v.val g := by
  obtain ⟨a,rfl⟩ := Detection.pi_surjective s g
  let X := P.primeRoot v.val (Or.inl v.property)
  apply neg_injective
  apply injective_tateChar p
  have he : ∀ b : ZMod p, P.realize.j (P.roots.ζ b) = tateChar p (-b) :=
    fun b => sign P.roots P.realize.j (RingHom.id qbar) P.realize.hu b
  rw [← he,X.action,map_div₀,P.realize.act]
  change a (radical p v.val.val) / radical p v.val.val =
    tateChar p (- -Kummer.cocycle p.val (primeUnit v.val.val) (Detection.bottom a))
  rw [neg_neg,Kummer.char_eq]
  rfl

variable [Finite Γ]
local notation "A" => quotientSites point M π
local notation "B" => KummerAction.Places.family (Packet.places P point)
local notation "K" => KummerAction.Family.kummer (B) (algebraMap (ZMod p) R) eqχ
local notation "u" => fun v => Cochain.primitive c (Sites.σ (A) v)

theorem coordinate (v : U) (g : GKS (supQ s)) :
    (K).κ v (π g) = algebraMap (ZMod p) R (κ hp v.val g) :=
  congrArg (algebraMap (ZMod p) R) (exponent hp P v g)

include hp in
theorem read_probe (v : U) (Y : U → Matrix d d R) :
    (K).correction Y (π (loc point s v.val.val (probe p v.val.val))) = Y v := by
  have h := P.split v.val (Or.inl v.property)
  rw [OldPrimes.Kummer.correction,Finset.sum_eq_single_of_mem v (Finset.mem_univ v),
    coordinate hp P eqχ,κ_local,(probe_spec h).2,map_one,one_smul]
  intro w _ hw
  rw [coordinate hp P eqχ,κ_off hp v.val w.val h (fun e => hw (Subtype.ext e)) _
    (probe_spec h).1,map_zero,zero_smul]

include hp in
theorem read_coefficient (data : OldData (A) U c (u)) (v : U) :
    coefficient (Primitive.inflate c π) p v.val = (K).coeff c (u) v := by
  let Y := (K).coeff c (u)
  let w := decompositionMap point π v.val (probe p v.val.val)
  have hw : w ∈ (A).inertia v.val :=
    ⟨_,(probe_spec (P.split v.val (Or.inl v.property))).1,rfl⟩
  have hz : ((K).subtract c Y).Z ((A).loc v.val w) ((u) v.val) = 0 := by
    ext i j
    exact (((K).split_iff c (u) data Y).mpr rfl v).2.2 i j w hw
  have e : (K).correction Y ((A).loc v.val w) = Y v := read_probe hp P eqχ v Y
  rw [OldPrimes.Kummer.subtract,c.normalize_Z,e] at hz
  exact sub_eq_zero.mp hz

theorem read_adjustment (data : OldData (A) U c (u)) (g : GKS (supQ s)) :
    adjustment hp U (Primitive.inflate c π) g = (K).correction ((K).coeff c (u)) (π g) := by
  unfold adjustment OldPrimes.Kummer.correction
  apply Finset.sum_congr rfl
  intro v _
  rw [coordinate hp P eqχ,read_coefficient hp P eqχ data]

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.exponent
#print axioms ECPoints.Global.Prime.Excision.History.read_coefficient
#print axioms ECPoints.Global.Prime.Excision.History.read_adjustment
