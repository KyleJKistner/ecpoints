import Bridge.HaarFiniteSupported

/-!
# Supplying the support conditions from a labelled pair

For each coordinate take the quotient of the two projected characters.
Flipping just this coordinate expresses that quotient as a ratio of two
actual marked maps. Local constancy therefore follows from the marking.
The shared labels imply full local equality on the retained places.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 8000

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

/-- The signed multiplicative change in a single coordinate. -/
def variation (i : I d) : ProfileChar p k := F.factor d i (y i) / F.factor d i (x i)

/-- The expansion convention is baseline times the selected ratios. -/
theorem pick_eq (b : I d → Bool) :
    ℓ.comp (mark ⟨d, Exposure.pick b x y⟩).1 =
      ℓ.comp (mark ⟨d, x⟩).1 * ∏ i, F.variation d x y i ^ (b i).toNat := by
  apply MonoidHom.ext
  intro g
  simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.finsetProd_apply,
    MonoidHom.pow_apply, F.expansion, mul_assoc, ← Finset.prod_mul_distrib]
  apply congrArg (F.outside d g * ·)
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hb : b i <;> simp [Exposure.pick, hb, variation]

/-- No separate continuity assumption for the individual factors. -/
theorem variation_lc (i : I d) : IsLocallyConstant (F.variation d x y i) := by
  let b : I d → Bool := fun j => decide (j = i)
  have hsingle : (∏ j, F.variation d x y j ^ (b j).toNat) = F.variation d x y i := by
    rw [Finset.prod_eq_single i]
    · simp [b]
    · intro j _ hj
      simp [b, hj]
    · simp
  have h := F.pick_eq d x y b
  rw [hsingle, mul_comm] at h
  rw [← (div_eq_iff_eq_mul.mpr h)]
  exact ((MarkedData.lc (mark ⟨d, Exposure.pick b x y⟩)).comp ℓ).div
    ((MarkedData.lc (mark ⟨d, x⟩)).comp ℓ)

/-- Outside the two quiet primes of this coordinate the ratio kills inertia. -/
theorem variation_inertia (i : I d) (q : Nat.Primes) (hq : ¬Quiet E p q)
    (g : GLoc q) (hg : g ∈ inertia q) : F.variation d x y i (loc q g) = 1 := by
  have ho (a : X d i) : q ≠ F.prime d i a := by
    rintro rfl
    exact hq (F.quiet d i a)
  rw [variation, MonoidHom.div_apply, F.unramified d i (y i) q (ho _) g hg,
    F.unramified d i (x i) q (ho _) g hg, div_one]

/-- The precise finite-support hypotheses from arbitrary matched draws. -/
theorem localSwitches (hv : ∀ i, v d i (x i) = v d i (y i)) :
    LocalSwitches E (ℓ.comp (mark ⟨d, x⟩).1) (F.variation d x y) := by
  constructor
  · rintro i q ⟨g, hg, hn⟩
    exact Classical.byContradiction fun hq => hn (F.variation_inertia d x y i q hq g hg)
  · intro i q hq g
    have hn : ¬Quiet E p q := by
      intro h
      obtain ⟨ha, hw⟩ := quiet_iff_width_zero.mp h
      exact hq.elim (fun ht => ht.2.2.ne' hw) ha
    apply local_eq_of_frob (q := q) (g := 1) (F.variation_lc d x y i)
      IsLocallyConstant.one (F.variation_inertia d x y i q hn) _ g
    rw [F.active_eq_outside] at hq
    rw [variation, MonoidHom.div_apply, F.matched d i (x i) (y i) (hv i) q hq, div_self',
      MonoidHom.one_apply]

/-- On the concrete archived paired history the label equalities are
automatic because both draws lie in the same cells. -/
theorem paired_localSwitches (z : Pair v) :
    LocalSwitches E (ℓ.comp (mark (left v z)).1)
      (F.variation z.1 (left v z).2 (right v z).2) :=
  F.localSwitches z.1 (left v z).2 (right v z).2
    (fun i => (z.2.2.1 i).property.trans (z.2.2.2 i).property.symm)

end ECPoints.Conductor.HaarFinite.ProfileFactors

#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.pick_eq
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.variation_lc
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.localSwitches
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.paired_localSwitches
