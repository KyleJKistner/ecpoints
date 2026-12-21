import Bridge.DiscWild
import OAI.NumberTheory.ShaFiniteness.Pad.Discr
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-!
# A bound on every integral distance between two local embeddings

The finite embedding type in the OpenAI discriminant formula uses the
completion of an algebraic closure. We pass to that convention through
the isometric comparison of closures used in ShaFiniteness.Pad.North.
Every embedding then occurs exactly once by Galois conjugation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace ECPoints.Discriminant
open OAI.NumberTheory.RankCircuits.XL North
open NumberField Module
open scoped Classical
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness
namespace Total
variable {K : Type} [Field K] [NumberField K] {q : Nat.Primes}

def compareClosure (q : Nat.Primes) : QL q ≃ₐ[ℚ_[q.val]] PadicAlgCl q.val :=
  IsAlgClosure.equiv _ _ _

def completePlace (q : Nat.Primes) : QL q →+* Cp q :=
  (algebraMap (PadicAlgCl q.val) (Cp q)).comp (compareClosure q).toRingEquiv.toRingHom

lemma complete_norm (x : QL q) : ‖completePlace q x‖ = ‖x‖ := by
  change ‖algebraMap _ _ (compareClosure q x)‖ = _
  rw [norm_algebraMap, norm_one, mul_one, NormedAlgebra.norm_eq_spectralNorm ℚ_[q.val],
    NormedAlgebra.norm_eq_spectralNorm ℚ_[q.val]]
  simp [spectralNorm]

variable (t : Total K q)

def embedding (σ : Gal(K/ℚ)) : FinEmb K q :=
  (completePlace q).comp (t.v.comp σ.toRingEquiv.toRingHom)

theorem embedding_injective : Function.Injective t.embedding := by
  intro σ τ e
  ext x
  exact t.v.injective ((completePlace q).injective (DFunLike.congr_fun e x))

theorem integral (x : 𝓞 K) : ‖t.v x‖ ≤ 1 := by
  rw [← complete_norm]
  exact finEmb_norm_le_one (t.embedding 1) x

theorem tame {x : K} (hx : ‖t.v x‖ ≤ 1) (σ : Gal(K/ℚ)) :
    ‖t.v (σ x - x)‖ < 1 := by
  rw [map_sub]
  exact (small_eq_iff q ((t.norm_conj σ x).le.trans hx) hx).mp (t.small_conj σ x)

variable [IsGalois ℚ K]

theorem onto : Function.Surjective t.embedding := by
  apply ((Fintype.bijective_iff_injective_and_card t.embedding).mpr
    ⟨t.embedding_injective, ?_⟩).surjective
  rw [aut_card, Embeddings.card]

theorem reduce_pair (v w : FinEmb K q) (x : K) :
    ∃ σ : Gal(K/ℚ), ‖v x - w x‖ = ‖t.v (σ x - x)‖ := by
  obtain ⟨a, rfl⟩ := t.onto v
  obtain ⟨b, rfl⟩ := t.onto w
  refine ⟨b⁻¹ * a, ?_⟩
  change ‖completePlace q (t.v (a x)) - completePlace q (t.v (b x))‖ = _
  rw [← map_sub, complete_norm, ← map_sub, ← t.norm_conj b ((b⁻¹ * a) x - x)]
  simp

include t in
theorem distances (a : ℕ) (ha : a = 1 ∨ a = 2 ∧ finrank ℚ K = q.val)
    (v w : FinEmb K q) (x : 𝓞 K) :
    ‖v x - w x‖ ^ finrank ℚ K ≤ ((q.val : ℝ)⁻¹) ^ a := by
  obtain ⟨σ, he⟩ := t.reduce_pair v w x
  rw [he]
  rcases ha with rfl | ⟨rfl, h⟩
  · rw [pow_one]
    exact t.one (t.tame (t.integral x) σ)
  · exact t.two h (t.integral x) σ

end Total
end ECPoints.Discriminant
#print axioms ECPoints.Discriminant.Total.distances
