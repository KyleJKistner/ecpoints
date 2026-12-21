import Bridge.HaarFiniteJetSchedule
import Bridge.HaarFiniteJetSlotPair
import Bridge.HaarFiniteSurjective

/-!
# Switch schedules from the inertia pattern of a box

Injectivity in each marked draw separates the supports of different
slots, including after crossing the two draws. The fixed part of
inertia need only vanish under the selected projection at the two
primes used for that switch.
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

include agree inj in
theorem crossed (x y : ∀ i, X d i) (i j : I d) (h : i ≠ j) :
    F.prime d i (x i) ≠ F.prime d j (y j) := by
  let z := Exposure.pick (fun a => decide (a = j)) x y
  have hi : z i = x i := by simp [z, Exposure.pick, h]
  have hj : z j = y j := by simp [z, Exposure.pick]
  intro he
  apply h
  apply inj z
  rw [agree, agree, hi, hj, he]

include agree inj in
theorem replacement_unramified (x y : ∀ i, X d i) (i : I d)
    (ne : F.prime d i (x i) ≠ F.prime d i (y i))
    (fixed : P.fixed d (F.prime d i (y i)) ≤ ℓ.ker) :
    ¬IsRamifiedAt (F.prime d i (y i)) (ℓ.comp (mark ⟨d,x⟩).1) := by
  have off : F.prime d i (y i) ∉ Set.range (P.prime ⟨d,x⟩) := by
    rintro ⟨j, he⟩
    rw [agree] at he
    by_cases h : j = i
    · exact ne (h ▸ he)
    exact F.crossed d P agree inj x y j i h he
  rintro ⟨g, hg, hn⟩
  exact hn (fixed (P.other ⟨d,x⟩ _ off ⟨g,hg,rfl⟩))

variable (x y : ∀ i, X d i) {T : Type} (place : T ↪ I d)

def schedule (ne : ∀ q, F.prime d (place q) (x (place q)) ≠ F.prime d (place q) (y (place q)))
    (fixed₀ : ∀ q, P.fixed d (F.prime d (place q) (x (place q))) ≤ ℓ.ker)
    (fixed₁ : ∀ q, P.fixed d (F.prime d (place q) (y (place q))) ≤ ℓ.ker)
    (full : ∀ q, (P.slot d (place q)).map ℓ = ⊤) :
    PairSchedule E (F.variation d x y) place where
  left i := F.prime d i (x i)
  right i := F.prime d i (y i)
  clean q := by
    let i := place q
    let z := Exposure.pick (fun a => decide (a = i)) x y
    have hz : z i = y i := by simp [z, Exposure.pick]
    refine F.primitive_of_slot d x y i (ne q)
      (F.replacement_unramified d P agree inj x y i (ne q) (fixed₁ q))
      (F.replacement_unramified d P agree inj z x i ?_ (fixed₀ q))
      (P.slot d i) ?_ (full q)
    · rw [hz]
      exact (ne q).symm
    · intro a
      rw [← agree a i]
      exact P.moving ⟨d,a⟩ i
  apart q z hn := by
    have h := place.injective.ne hn
    exact ⟨⟨F.crossed d P agree inj x x _ _ h, F.crossed d P agree inj x y _ _ h⟩,
      F.crossed d P agree inj y x _ _ h, F.crossed d P agree inj y y _ _ h⟩

end ECPoints.Conductor.HaarFinite.ProfileFactors

#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.crossed
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.schedule
