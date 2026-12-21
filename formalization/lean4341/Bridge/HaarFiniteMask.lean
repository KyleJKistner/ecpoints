import Bridge.HaarFiniteExpansion

/-!
# Common trial bits on boxes with different position types

Extend an injective placement by false on unused positions. The actual
paired draw then admits a simultaneous model indexed by the common
trial slots. The placement only needs to exist on the history at hand.
The global mask itself still depends solely on outside data and labels.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 8900

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement ECPoints.Global.RelativeVariety
open Selmer Selmer.Boxes
open scoped Classical

section Extension

variable {I J : Type}

/-- A bit of the common trial space is used once. All other positions
retain the first draw. -/
def extendBits (u : J ↪ I) (b : J → Bool) : I → Bool :=
  Function.extend u b (fun _ => false)

theorem extendBits_apply (u : J ↪ I) (b : J → Bool) (j : J) :
    extendBits u b (u j) = b j := u.injective.extend_apply _ _ _

theorem extendBits_unused (u : J ↪ I) (b : J → Bool) (i : I) (h : i ∉ Set.range u) :
    extendBits u b i = false := Function.extend_apply' _ _ _ h

variable [Fintype I] [Fintype J]

theorem prod_extendBits {M : Type*} [CommMonoid M] (u : J ↪ I)
    (b : J → Bool) (δ : I → M) :
    (∏ i, δ i ^ (extendBits u b i).toNat) = ∏ j, δ (u j) ^ (b j).toNat := by
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map u))]
  · rw [Finset.prod_map]
    simp only [extendBits_apply]
  · intro i _ hi
    have hn : i ∉ Set.range u := by
      rintro ⟨j, rfl⟩
      exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    rw [extendBits_unused u b i hn, Bool.toNat_false, pow_zero]

end Extension

namespace ProfileFactors

variable {p : Nat.Primes} {k : ℕ} {G : Type} [CommGroup G] [Fintype G]
    {D J : Type} {I : D → Type} {X L : (a : D) → I a → Type}
    [∀ a, Fintype (I a)] [Fintype J]
    {E : WeierstrassCurve ℚ} [E.IsElliptic] {odd : 3 ≤ p.val}
    {ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))}
    {v : ∀ a i, X a i → L a i} {mark : Draw X → MarkedExt G}
    (F : ProfileFactors E ℓ v mark)
    (s : (J → Bool) → ∀ a, (∀ i, L a i) → I a → Bool)
    (z : Pair v) (u : J ↪ I z.1)
    (hs : ∀ b, s b z.1 z.2.1 = extendBits u b)

include hs in
theorem mask_eq (b : J → Bool) :
    ℓ.comp (mark (choose v (s b) z)).1 =
      ℓ.comp (mark (left v z)).1 *
        ∏ j, F.variation z.1 (left v z).2 (right v z).2 (u j) ^ (b j).toNat := by
  rw [← switched_mask (v := v) (mark := mark) (s b) z, hs,
    switched_pick (mark := mark)]
  exact (F.pick_eq z.1 (left v z).2 (right v z).2 _).trans
    (congrArg (ℓ.comp (mark (left v z)).1 * ·) (prod_extendBits u b _))

variable [DecidableEq J]

include F hs in
/-- Use a common bit type such as `TrialSlots m l r`, even when the
box positions have a different cardinality. -/
theorem present_mask (hi : (Curve.residual E p).IsIrreducible)
    {d : ℕ} (hd : dimension ℓ (family E p k odd ℓ) (mark (left v z)) = d) :
    SwitchPresentation E odd ℓ (fun b => mark (choose v (s b) z)) d := by
  let δ := F.variation z.1 (left v z).2 (right v z).2
  have h := F.paired_localSwitches z
  have h' : LocalSwitches E (ℓ.comp (mark (left v z)).1) (fun j => δ (u j)) :=
    ⟨fun j => h.quiet (u j), fun j => h.fixed (u j)⟩
  exact present_switches E odd ℓ hi (mark (left v z)) _ _
    (fun j => F.variation_lc _ _ _ (u j)) h' (F.mask_eq s z u hs) hd

end ProfileFactors
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.prod_extendBits
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.mask_eq
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.present_mask
