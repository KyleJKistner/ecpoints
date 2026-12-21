import Bridge.CommonHistoryChoices
import Bridge.HaarFiniteJetSlotPair

/-!
# Second label from the original marked extension

The baseline x alone suffices to construct a prime in its projected support.
There is no dependence of this label on any replacement draw y.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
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
    (F : ProfileFactors E ℓ v mark) (d : D) (x : ∀ i, X d i)


def baselineLabel (i : I d) (slot : Subgroup G)
    (moving : (inertia (F.prime d i (x i))).map
      ((mark ⟨d, x⟩).1.comp (loc (F.prime d i (x i)))) = slot)
    (full : slot.map ℓ = ⊤) :
    BaselineLabel E (ℓ.comp (mark ⟨d, x⟩).1) := by
  have active : ∃ g ∈ inertia (F.prime d i (x i)),
      reducedCharacter (ℓ.comp (mark ⟨d, x⟩).1) (loc (F.prime d i (x i)) g) ≠ 1 := by
    obtain ⟨g, hg, h⟩ := full_at_of_slot ℓ (mark ⟨d, x⟩).1 _ slot moving full
    refine ⟨g, hg, ?_⟩
    rw [reducedCharacter, MonoidHom.comp_apply, h]
    intro hn
    have hx := congrArg Multiplicative.toAdd hn
    change ZMod.castHom (dvd_pow_self p.val (Nat.succ_ne_zero k)) (ZMod p.val) 1 = 0 at hx
    rw [map_one] at hx
    exact one_ne_zero hx
  have lc : IsLocallyConstant (ℓ.comp (mark ⟨d, x⟩).1) :=
    (MarkedData.lc (mark ⟨d, x⟩)).comp ℓ
  refine ⟨F.prime d i (x i), ?_, F.quiet d i (x i),
    tame_split (F.quiet d i (x i)).away _ (reducedCharacter_lc lc) active⟩
  obtain ⟨g,hg,hn⟩ := active
  exact ⟨g, hg, fun h => hn (reduced_one _ h)⟩

theorem baselineLabel_prime (i : I d) (slot : Subgroup G)
    (moving : (inertia (F.prime d i (x i))).map
      ((mark ⟨d, x⟩).1.comp (loc (F.prime d i (x i)))) = slot)
    (full : slot.map ℓ = ⊤) :
    (F.baselineLabel d x i slot moving full).q = F.prime d i (x i) := rfl

end ECPoints.Conductor.HaarFinite.ProfileFactors

namespace ECPoints.Conductor.HaarFinite.PairSchedule

open ECPoints.Statement

variable {A I : Type} [Fintype A] {place : A ↪ I}
    {p : Nat.Primes} {k : ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}
    (C : PairSchedule E δ place) (r : A → ℕ) (q : A)
    (S : SwitchSource E χ δ) (aux : S.Auxiliary)

theorem known_support (L : BaselineLabel E χ) (h : C.left (place q) ≠ L.q)
    (new : ¬IsRamifiedAt (C.right (place q)) χ) :
    ((C.step r q S aux).baselineCut L h new).support =
      priorSupport E χ ∅ (insert L.q
        (earlierPrimes (previous place r q) C.left C.right)) :=
  ((C.step r q S aux).baselineCut L h new).support_eq

/-- This choice uses only the index set and the index about to be read. -/
def spare [Nontrivial A] (q : A) : A := Classical.choose (exists_ne q)

omit [Fintype A] in
theorem spare_ne [Nontrivial A] (q : A) : q ≠ spare q :=
  Ne.symm (Classical.choose_spec (exists_ne q))

def spareCut [Nontrivial A] : (C.step r q S aux).Cut :=
  C.otherCut r q S aux (spare q) (spare_ne q)

theorem spare_support [Nontrivial A] :
    (C.spareCut r q S aux).support =
      priorSupport E χ ∅ (insert (C.left (place (spare q)))
        (earlierPrimes (previous place r q) C.left C.right)) :=
  C.other_support r q S aux _ (spare_ne q)

end ECPoints.Conductor.HaarFinite.PairSchedule

#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.baselineLabel
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.baselineLabel_prime
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.known_support
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.spare_support
