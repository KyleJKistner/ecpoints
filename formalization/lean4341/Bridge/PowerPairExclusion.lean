import Bridge.PowerPairMarginal

/-!
# Exceptional fields for any coupling of two marked draws

Two samples can have the same exterior labels and can use different
conditional draws for the exposed sites. Independence is not required.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6400

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open Selmer.Support
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G]
  (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
  {X : ℝ}

def product (φ ψ : ↥(MarkedSpace G X)) :=
  kwConductor (fixedField φ.val) * kwConductor (fixedField ψ.val)

variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good)
  (T : ℝ → ℕ)

theorem erase_pair {t : ℕ} (φ ψ : ↥(MarkedSpace G X)) (h : hit F t (product φ ψ)) :
    hit (erase F p) t (tame p hp hG φ * tame p hp hG ψ) := by
  obtain ⟨a,ha⟩ := factor p hp hG φ
  obtain ⟨b,hb⟩ := factor p hp hG ψ
  apply hit_erase F p (n := a+b)
  simpa only [product,ha,hb,pow_add,mul_mul_mul_comm (p.val^a) (tame p hp hG φ)] using h

variable [Nontrivial G]

include hp hG in
theorem screened (ht : Tendsto T atTop atTop) :
    ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {Ω : Type} (s : Finset Ω) (w : Ω → ℝ)
        (f g : Ω → ↥(MarkedSpace G X)),
      (∀ a ∈ s, 0 ≤ w a) → Dominated s w f → Dominated s w g →
      ∑ a ∈ s.filter (fun a => hit F (T X) (product (f a) (g a))), w a ≤ E X := by
  let B := 2 * multiplicity p hG
  have hb : 0 < B := mul_pos (by norm_num) (multiplicity_pos p hG)
  obtain ⟨Z,hZ,h⟩ := two_copy_bad_field_prob_tendsto_zero G {p} (dyadic (erase F p))
    (fun X => (T X : ℝ)) (tendsto_natCast_atTop_atTop.comp ht)
  refine ⟨fun X => Z X * B, by simpa using hZ.mul_const B, ?_⟩
  filter_upwards [h,comparison p hp hG,ht.eventually (eventually_ge_atTop 1)] with X hz hc hx
  intro Ω s w f g hw hf hg
  have bound (r : Ω → ↥(MarkedSpace G X)) (hr : Dominated s w r) (u : ℕ) :
      ∑ a ∈ s.filter (fun a => u ∣ tame p hp hG (r a)), w a / B ≤ divProb G {p} X u := by
    rw [← Finset.sum_div,div_le_iff₀ hb,mul_comm]
    refine le_trans ?_ (hc u)
    refine le_trans ?_ (hr (fun φ => u ∣ tame p hp hG φ))
    apply le_of_eq
    exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  rw [← div_le_iff₀ hb,Finset.sum_div]
  refine le_trans ?_ (hz s (fun a => w a / B)
    (fun a => tame p hp hG (f a)) (fun a => tame p hp hG (g a))
    (fun a ha => div_nonneg (hw a ha) hb.le) (bound f hf) (bound g hg))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun a ha _ => div_nonneg (hw a (Finset.mem_filter.mp ha).1) hb.le)
  intro a ha
  obtain ⟨ha',hbad⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨ha',(hit_iff (erase F p) hx _).mp
    (erase_pair p hp hG F (f a) (g a) hbad)⟩

end ECPoints.Exclusion.Pair
#print axioms ECPoints.Exclusion.Pair.screened
