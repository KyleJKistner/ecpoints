import Bridge.HaarFiniteNorthProfile

/-!
# From sampled Frobenius labels to full profile equality

At a prime where the two characters agree on inertia, one Frobenius
label suffices for equality on the entire local group. For marked
extensions the required local constancy is automatic.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Global.NorthBridge ECPoints.Curve
open scoped Classical

variable {p q : Nat.Primes} {k : ℕ} {G : Type} [CommGroup G]

/-- The argument of Mark.local_of_frob for arbitrary multiplicative
targets. Agreement on inertia includes ramified baselines. -/
theorem local_eq_of_frob {f g : GQ →* G} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (hi : ∀ x ∈ inertia q, f (loc q x) = g (loc q x))
    (hF : f (loc q (frob q)) = g (loc q (frob q))) (x : GLoc q) :
    f (loc q x) = g (loc q x) := by
  let pair := fun u : GQ => (f u, g u)
  have hl : IsLocallyConstant (pair ∘ loc q) :=
    (hf.prodMk hg).comp_continuous (North.continuous_loc q)
  obtain ⟨n, i, hin, he⟩ := north_generates q x _
    ((IsLocallyConstant.iff_eventually_eq _).mp hl x)
  have hx : pair (loc q (frob q ^ n * i)) = pair (loc q x) := he
  change (pair (loc q x)).1 = (pair (loc q x)).2
  rw [← hx]
  simp only [pair, map_mul, map_pow, hF, hi i hin]

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- No labels at good inactive primes are required. -/
theorem profileOf_eq_of_labels {χ ψ : ProfileChar p k}
    (hc : IsLocallyConstant χ) (hd : IsLocallyConstant ψ)
    (hi : ∀ q, IsBadPrime E p q ∨ 0 < localWidth E p q →
      ∀ x ∈ inertia q, χ (loc q x) = ψ (loc q x))
    (hF : ∀ q, q ∈ (profileOf E p k ψ).active ∨ IsBadPrime E p q →
      χ (loc q (frob q)) = ψ (loc q (frob q))) :
    profileOf E p k χ = profileOf E p k ψ := by
  apply profileOf_eq_of_restrictions E (fun q _ hw => hi q (Or.inr hw))
  intro q hq
  have hv : IsBadPrime E p q ∨ 0 < localWidth E p q :=
    hq.elim (fun ha => Or.inr ha.2.2) Or.inl
  exact local_eq_of_frob hc hd (hi q hv) (hF q hq)

variable [Fintype G] (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))

/-- The two characters are the actual projected marked maps. -/
theorem marked_profile_eq_of_labels (φ ψ : MarkedExt G)
    (hi : ∀ q, IsBadPrime E p q ∨ 0 < localWidth E p q →
      ∀ x ∈ inertia q, ℓ (φ.1 (loc q x)) = ℓ (ψ.1 (loc q x)))
    (hF : ∀ q, q ∈ (profileOf E p k (ℓ.comp ψ.1)).active ∨ IsBadPrime E p q →
      ℓ (φ.1 (loc q (frob q))) = ℓ (ψ.1 (loc q (frob q)))) :
    profileOf E p k (ℓ.comp φ.1) = profileOf E p k (ℓ.comp ψ.1) :=
  profileOf_eq_of_labels E ((MarkedData.lc φ).comp ℓ) ((MarkedData.lc ψ).comp ℓ) hi hF

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.local_eq_of_frob
#print axioms ECPoints.Conductor.HaarFinite.profileOf_eq_of_labels
#print axioms ECPoints.Conductor.HaarFinite.marked_profile_eq_of_labels
