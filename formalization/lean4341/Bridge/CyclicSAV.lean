import Bridge.CyclicFrequency
import Bridge.CurveRank

/-!
# The finite abelian top-rank test on actual rational point groups

Use Mordell–Weil over the cut field to discharge the finite
generation input. These statements do not require finiteness of
the Tate–Shafarevich group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace ECPoints.CyclicRank
open SAV Function ECPoints.Curve Filter Topology
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

variable {G : Type} [CommGroup G] [Finite G]
  (A : AbVar ℚ) (p : Nat.Primes) (hG : IsPGroup p.val G)

omit [Finite G] in
theorem point_fg (φ : GQ →* G) (lc : IsLocallyConstant φ) :
    Module.Finite ℤ (A.Point (Record.cut φ)) := by
  let := (Record.cut_galois φ lc).1
  let := NumberField.of_module_finite ℚ (Record.cut φ)
  let : MW := SAV.mordellWeil
  exact MW.fg A (Record.cut φ)

include hG in
theorem point_iff (φ : GQ →* G) (lc : IsLocallyConstant φ) (onto : Surjective φ) :
    Module.rank ℤ (A.Point (Record.cut φ)) = Module.rank ℤ (A.Point ℚ) ↔
      ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))), Surjective ℓ →
        Module.rank ℤ (A.Point (Record.cut (ℓ.comp φ))) = Module.rank ℤ (A.Point ℚ) := by
  let := point_fg A φ lc
  exact all_orders A φ lc onto p hG

include hG in
theorem top_probability {I : Type*} (φ : I → (GQ →* G))
    (lc : ∀ i, IsLocallyConstant (φ i)) (onto : ∀ i, Surjective (φ i))
    (S : ℝ → Set I) (hS : ∀ X, (S X).Finite)
    (hne : ∀ᶠ X in atTop, (S X).Nonempty)
    (tests : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))), Surjective ℓ →
      Tendsto (fun X => probability (S X) (fun i =>
        Module.rank ℤ (A.Point (Record.cut (ℓ.comp (φ i)))) = Module.rank ℤ (A.Point ℚ)))
        atTop (𝓝 1)) :
    Tendsto (fun X => probability (S X) (fun i =>
      Module.rank ℤ (A.Point (Record.cut (φ i))) = Module.rank ℤ (A.Point ℚ)))
      atTop (𝓝 1) :=
  pgroup_tendsto A φ lc onto (fun i => point_fg A (φ i) (lc i)) p hG S
    (hne.mono fun X h => ⟨hS X,h⟩) tests

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.point_iff
#print axioms ECPoints.CyclicRank.top_probability
