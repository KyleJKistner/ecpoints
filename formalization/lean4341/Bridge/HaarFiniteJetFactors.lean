import Bridge.HaarFiniteJetSource
import Bridge.HaarFiniteSlotFactors

/-!
# Inertia witnesses from the actual paired factors

For each retained earlier switch we use the replacement prime.
Only that prime must be disjoint from the other selected primes,
and its projected factor must have full inertia image.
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
    (F : ProfileFactors E ℓ v mark) (d : D) (x y : ∀ i, X d i)
    {T : Type} (u : T → I d)

def atPrime (i : T) : Nat.Primes := F.prime d (u i) (x (u i))

theorem supported {s : Set Nat.Primes}
    (hx : ∀ i, F.atPrime d x u i ∈ s) (hy : ∀ i, F.atPrime d y u i ∈ s)
    (i : T) (q : Nat.Primes) (hr : IsRamifiedAt q (F.variation d x y (u i))) : q ∈ s := by
  by_contra hq
  have ho (z : ∀ i, X d i) (h : F.atPrime d z u i ∈ s) :
      q ≠ F.prime d (u i) (z (u i)) := by
    intro hqz
    exact hq (by rw [hqz]; exact h)
  obtain ⟨g, hg, hn⟩ := hr
  apply hn
  change F.variation d x y (u i) (loc q g) = 1
  rw [variation, MonoidHom.div_apply, F.unramified _ _ _ _ (ho y (hy i)) g hg,
    F.unramified _ _ _ _ (ho x (hx i)) g hg, div_one]

theorem inertiaWitnesses
    (fresh : ∀ i j, F.atPrime d y u i ≠ F.atPrime d x u j)
    (separate : Function.Injective (F.atPrime d y u))
    (full : ∀ i, ∃ g ∈ inertia (F.atPrime d y u i),
      F.factor d (u i) (y (u i)) (loc (F.atPrime d y u i) g) = Multiplicative.ofAdd 1) :
    InertiaWitnesses E (F.variation d x y ∘ u) := by
  intro i
  obtain ⟨g, hg, he⟩ := full i
  refine ⟨F.atPrime d y u i, F.quiet d (u i) (y (u i)), g, hg, ?_, ?_⟩
  · rw [Function.comp_apply, variation, MonoidHom.div_apply, he,
      F.unramified _ _ _ _ (fresh i i) g hg, div_one]
  · intro j hj
    have hn : F.atPrime d y u i ≠ F.atPrime d y u j := fun he => hj (separate he.symm)
    rw [Function.comp_apply, variation, MonoidHom.div_apply, F.unramified _ _ _ _ hn g hg,
      F.unramified _ _ _ _ (fresh i j) g hg, div_one]

/-- The law in the box with only the selected coordinate replaced. -/
def oneReplacement (i : I d) : Draw X :=
  ⟨d, Exposure.pick (fun j => decide (j = i)) x y⟩

theorem oneReplacement_eq (i : I d) :
    ℓ.comp (mark (oneReplacement d x y i)).1 =
      ℓ.comp (mark ⟨d, x⟩).1 * F.variation d x y i := by
  rw [oneReplacement, F.pick_eq, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Unramifiedness of the baseline at the fresh prime and full
projected image of the one-coordinate replacement supply the witness.
The displayed equality is the `moving` field of the box pattern. -/
theorem witnesses_of_slot
    (fresh : ∀ i j, F.atPrime d y u i ≠ F.atPrime d x u j)
    (separate : Function.Injective (F.atPrime d y u))
    (old : ∀ i, ¬IsRamifiedAt (F.atPrime d y u i) (ℓ.comp (mark ⟨d, x⟩).1))
    (slot : I d → Subgroup G)
    (moving : ∀ i, (inertia (F.atPrime d y u i)).map
      ((mark (oneReplacement d x y (u i))).1.comp (loc (F.atPrime d y u i))) = slot (u i))
    (full : ∀ i, (slot (u i)).map ℓ = ⊤) :
    InertiaWitnesses E (F.variation d x y ∘ u) := by
  refine F.inertiaWitnesses d x y u fresh separate ?_
  intro i
  have hm : Multiplicative.ofAdd 1 ∈ (slot (u i)).map ℓ := by
    rw [full i]
    trivial
  rw [← moving i] at hm
  obtain ⟨a, ⟨g, hg, rfl⟩, he⟩ := hm
  have ho : (ℓ.comp (mark ⟨d, x⟩).1) (loc (F.atPrime d y u i) g) = 1 :=
    Classical.byContradiction fun hn => old i ⟨g, hg, hn⟩
  refine ⟨g, hg, ?_⟩
  change ℓ.comp (mark (oneReplacement d x y (u i))).1 (loc (F.atPrime d y u i) g) =
    Multiplicative.ofAdd 1 at he
  rw [F.oneReplacement_eq, MonoidHom.mul_apply, ho, one_mul, variation,
    MonoidHom.div_apply, F.unramified _ _ _ _ (fresh i i) g hg, div_one] at he
  exact he

end ECPoints.Conductor.HaarFinite.ProfileFactors

#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.supported
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.inertiaWitnesses
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.witnesses_of_slot
