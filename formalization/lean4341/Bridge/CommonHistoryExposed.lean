import Bridge.CommonHistoryBaseline
import Bridge.HaarFiniteJetOfPattern

/-!
# Conditioning that uses no replacement after the current prefix

Place r q orders positions in the sampling schedule. The arguments of
exposedPrimes and exposedCharacters are the complete original tuple and
only those replacement entries whose positions are strictly earlier.
A flag can be any other original slot with full projected inertia, even
an unselected one. With two selected positions it is automatic.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8100
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.ProfileFactors

open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Global.NorthBridge
open Selmer Selmer.Boxes
open scoped Classical

variable {p : Nat.Primes} {k : ℕ} {G : Type} [CommGroup G] [Fintype G]
    {D : Type} {I : D → Type} {X L : (d : D) → I d → Type}
    [∀ d, Fintype (I d)]
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))}
    {v : ∀ d i, X d i → L d i} {mark : Draw X → MarkedExt G}
    (F : ProfileFactors E ℓ v mark) (d : D)
    (P : Fibres.Pattern fun z => (mark z).1)
    (agree : ∀ (z : ∀ i, X d i) i, P.prime ⟨d,z⟩ i = F.prime d i (z i))
    (inj : ∀ z : ∀ i, X d i, Function.Injective (P.prime ⟨d,z⟩))


open PairSchedule

variable {T : Type} [Fintype T] (place : T ↪ I d) (r : T → ℕ) (q : T)
    (x : ∀ i, X d i) (z : ∀ a : ↥(earlier r q), X d (place a.val))

def exposedPrimes (flag : I d) : Finset Nat.Primes :=
  insert (F.prime d flag (x flag))
    (Finset.univ.image (fun a : ↥(earlier r q) => F.prime d (place a.val) (x (place a.val))) ∪
     Finset.univ.image (fun a : ↥(earlier r q) => F.prime d (place a.val) (z a)))

def exposedCharacters (a : ↥(earlier r q)) : ProfileChar p k :=
  F.factor d (place a.val) (z a) / F.factor d (place a.val) (x (place a.val))

variable (y : ∀ i, X d i)
    (ne : ∀ a, F.prime d (place a) (x (place a)) ≠ F.prime d (place a) (y (place a)))
    (fixed₀ : ∀ a, P.fixed d (F.prime d (place a) (x (place a))) ≤ ℓ.ker)
    (fixed₁ : ∀ a, P.fixed d (F.prime d (place a) (y (place a))) ≤ ℓ.ker)
    (full : ∀ a, (P.slot d (place a)).map ℓ = ⊤)
    (S : SwitchSource E (ℓ.comp (mark ⟨d,x⟩).1) (F.variation d x y)) (aux : S.Auxiliary)
    (flag : I d) (diff : place q ≠ flag) (used : (P.slot d flag).map ℓ = ⊤)

local notation "C" => F.schedule d P agree inj x y place ne fixed₀ fixed₁ full
local notation "Z" => F.exposedPrimes d place r q x z flag

theorem exposed_characters
    (past : ∀ a : ↥(earlier r q), z a = y (place a.val)) :
    F.exposedCharacters d place r q x z = F.variation d x y ∘ previous place r q := by
  funext a
  unfold exposedCharacters
  rw [past]
  rfl

def originalCut : ((C).step r q S aux).Cut :=
  ((C).step r q S aux).baselineCut
    (F.baselineLabel d x flag (P.slot d flag)
      (by rw [← agree x flag]; exact P.moving ⟨d,x⟩ flag) used)
    (F.crossed d P agree inj x x (place q) flag diff)
    (F.replacement_unramified d P agree inj x y (place q) (ne q) (fixed₁ q))

local notation "P₀" => F.originalCut d P agree inj place r q x y ne fixed₀ fixed₁ full S aux flag diff used

theorem original_primes
    (past : ∀ a : ↥(earlier r q), z a = y (place a.val)) :
    (P₀).previous = (Z) := by
  have hz : z = fun a : ↥(earlier r q) => y (place a.val) := funext past
  subst z
  rfl

theorem original_support
    (past : ∀ a : ↥(earlier r q), z a = y (place a.val)) :
    (P₀).support = priorSupport E (ℓ.comp (mark ⟨d,x⟩).1) ∅ (Z) := by
  rw [(P₀).support_eq, F.original_primes d P agree inj place r q x z y ne fixed₀ fixed₁ full
    S aux flag diff used past]

/-- With two selected positions no auxiliary choice is needed. -/
theorem exposed_support [Nontrivial T]
    (past : ∀ a : ↥(earlier r q), z a = y (place a.val)) :
    ((C).spareCut r q S aux).support = priorSupport E (ℓ.comp (mark ⟨d,x⟩).1) ∅
      (F.exposedPrimes d place r q x z (place (spare q))) := by
  have hz : z = fun a : ↥(earlier r q) => y (place a.val) := funext past
  subst z
  exact (C).spare_support r q S aux

end ECPoints.Conductor.HaarFinite.ProfileFactors

#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.exposed_characters
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.original_support
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.exposed_support
