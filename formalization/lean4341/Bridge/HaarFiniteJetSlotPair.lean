import Bridge.HaarFiniteJetPrimitive
import Bridge.HaarFiniteJetFactors

/-!
# A primitive pair from the marked inertia pattern

The original draw and the draw with a single changed coordinate
have full projected inertia at their own primes. Unramifiedness at
one another's primes forces both inertia residues of the difference
to be nonzero.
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

theorem full_at_of_slot {p : Nat.Primes} {k : ℕ} {G : Type} [CommGroup G]
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))) (f : GQ →* G) (q : Nat.Primes)
    (slot : Subgroup G)
    (moving : (inertia q).map (f.comp (loc q)) = slot)
    (full : slot.map ℓ = ⊤) :
    ∃ g ∈ inertia q, (ℓ.comp f) (loc q g) = Multiplicative.ofAdd 1 := by
  have h : Multiplicative.ofAdd 1 ∈ slot.map ℓ := by rw [full]; trivial
  rw [← moving] at h
  obtain ⟨a, ⟨g, hg, rfl⟩, he⟩ := h
  exact ⟨g, hg, he⟩

variable {p : Nat.Primes} {k : ℕ} {G : Type} [CommGroup G] [Fintype G]
    {D : Type} {I : D → Type} {X L : (d : D) → I d → Type}
    [∀ d, Fintype (I d)]
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))}
    {v : ∀ d i, X d i → L d i} {mark : Draw X → MarkedExt G}
    (F : ProfileFactors E ℓ v mark) (d : D) (x y : ∀ i, X d i)

theorem primitive_of_slot (i : I d)
    (ne : F.prime d i (x i) ≠ F.prime d i (y i))
    (old : ¬IsRamifiedAt (F.prime d i (y i)) (ℓ.comp (mark ⟨d, x⟩).1))
    (new : ¬IsRamifiedAt (F.prime d i (x i)) (ℓ.comp (mark (oneReplacement d x y i)).1))
    (slot : Subgroup G)
    (moving : ∀ z : ∀ a, X d a, (inertia (F.prime d i (z i))).map
      ((mark ⟨d, z⟩).1.comp (loc (F.prime d i (z i)))) = slot)
    (full : slot.map ℓ = ⊤) :
    PrimitivePair E (F.variation d x y i) (F.prime d i (x i)) (F.prime d i (y i)) := by
  let α := ℓ.comp (mark ⟨d, x⟩).1
  let β := ℓ.comp (mark (oneReplacement d x y i)).1
  have he : F.variation d x y i = β / α := by
    unfold β α
    rw [F.oneReplacement_eq, mul_comm, mul_div_cancel_right]
  refine ⟨ne, F.quiet d i (x i), F.quiet d i (y i), F.variation_lc d x y i, ?_, ?_, ?_⟩
  · obtain ⟨g, hg, h⟩ := full_at_of_slot ℓ (mark ⟨d, x⟩).1 _ slot (moving x) full
    have ho : β (loc (F.prime d i (x i)) g) = 1 :=
      Classical.byContradiction fun hn => new ⟨g, hg, hn⟩
    refine ⟨g, hg, ?_⟩
    change α (loc (F.prime d i (x i)) g) = Multiplicative.ofAdd 1 at h
    rw [he, reducedCharacter, MonoidHom.comp_apply, MonoidHom.div_apply, ho, h, one_div]
    intro hn
    have hx := congrArg Multiplicative.toAdd hn
    change ZMod.castHom (dvd_pow_self p.val (Nat.succ_ne_zero k)) (ZMod p.val)
      (-1) = 0 at hx
    rw [map_neg, map_one] at hx
    exact neg_ne_zero.mpr one_ne_zero hx
  · have hm := moving (Exposure.pick (fun j => decide (j = i)) x y)
    have hy : Exposure.pick (fun j => decide (j = i)) x y i = y i := by simp [Exposure.pick]
    rw [hy] at hm
    obtain ⟨g, hg, h⟩ := full_at_of_slot ℓ (mark (oneReplacement d x y i)).1 _ slot hm full
    have ho : α (loc (F.prime d i (y i)) g) = 1 :=
      Classical.byContradiction fun hn => old ⟨g, hg, hn⟩
    refine ⟨g, hg, ?_⟩
    change β (loc (F.prime d i (y i)) g) = Multiplicative.ofAdd 1 at h
    rw [he, reducedCharacter, MonoidHom.comp_apply, MonoidHom.div_apply, h, ho, div_one]
    intro hn
    have hx := congrArg Multiplicative.toAdd hn
    change ZMod.castHom (dvd_pow_self p.val (Nat.succ_ne_zero k)) (ZMod p.val) 1 = 0 at hx
    rw [map_one] at hx
    exact one_ne_zero hx
  · intro q ha hb g hg
    rw [variation, MonoidHom.div_apply, F.unramified _ _ _ _ hb g hg,
      F.unramified _ _ _ _ ha g hg, div_one]

end ECPoints.Conductor.HaarFinite.ProfileFactors

#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.primitive_of_slot
