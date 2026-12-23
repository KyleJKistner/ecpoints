import MRField.ResidualStart
import MRField.DigitsInto

/-! # From surviving Selmer digits to the residual spaces in the sampling process -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l) {φ : GK k →* Indices p a} {hc : IsLocallyConstant φ}
variable (θ : Labels k p a) (s : Finset Marked)

def Covers (A : AbVar k) (φ : GK k →* Indices p a) (s : Finset Marked) :=
  (∀ v ∈ s, suitable A φ v) ∧
  ∀ v, suitable A φ v → ∃ w ∈ s, site k v = site k w

def Agrees (φ : GK k →* Indices p a) (θ : Labels k p a) (s : Finset Marked) :=
  ∀ v ∈ s, ∀ g ∈ groupAt k v, θ v g = φ g

variable (hc : IsLocallyConstant φ) (hs : Covers A φ s) (ha : Agrees φ θ s)
include hs ha in
theorem enters {z : GK k → N.Space} (hz : z ∈ (specialize N φ hc).admissible)
    (ht : ∀ g, N.parameter (z g) = 0) : z ∈ space N (full N) θ s := by
  have hk : ∀ g, (p^1) • z g = 0 :=
    fun g => by rw [pow_one]; exact (neutral N).killed_first (ht g)
  refine ⟨⟨hz.1.1,fun g t => ?_⟩,fun g => ht g,?_,?_⟩
  · exact (hz.1.2 g t).trans
      (congrArg (z g + ·) (same_residual N φ hc (ht t) g))
  · intro v hv
    have hv' := hs.1 v hv
    rw [local_agrees N (full N) θ v hc hv' (ha _ hv)]
    exact marked_condition v.2 hv'.1 (specialize N φ hc) hz hk hv'.2
      (useBlock N (full N) φ hc) (fun g => ht g)
  intro v hv hn g hg
  have hu : quietAt k v ≤ φ.ker := by
    by_contra h
    obtain ⟨w,hw,he⟩ := hs.2 v ⟨hv,h⟩
    exact hn w hw he
  exact vanish v.2 hv (specialize N φ hc) hz hk hg (hu hg)

include hs ha in
theorem survivals : surviving A φ hc l ≤ rnk N (full N) θ s := by
  exact (specialize N φ hc).surviving_le (space N (full N) θ s)
    (finite_space N (full N) θ s) (fun _ => enters N θ s hc hs ha)

end MRField.Ambient
#print axioms MRField.Ambient.survivals
