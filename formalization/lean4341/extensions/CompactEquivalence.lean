import TestEuler

/-!
# Exact finite criterion for the compact cup assumption

The converse uses injectivity of the scalar trace on cohomology,
the local pairing and a one-sided Euler bound. All of these are
already available at the point of use in the presentation theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6800
noncomputable section
namespace Selmer.ArithDual.Audit
open Filter Primitive Boundary Bar ResidualRows ContinuousFibre
  ContinuousTail ResidualSplitting ScalarRealization.Compact Subcomplex Module
open ContinuousTail.Extension
variable {k W Γ S : Type*} [Field k] [AddCommGroup W] [Module k W] [Group Γ]
  {N : Γ → Filter Γ} {A : Sites Γ S} {L : Γ →* Module.End k W}
  {O : ∀ v, A.D v → Filter (A.D v)} (G : Diagram A L N O)
  [StarRing k] [TrivialStar k] {f : Translation.Form k W} {χ : Γ →* k}
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  {tr : A.Top k →ₗ[k] k} (kill : Descends A χ tr N O)
  [FiniteDimensional k (LocalH1 A L O)] [FiniteDimensional k (PlaceH1 L N)]
  [FiniteDimensional k (H2 G)]
  (tate : Function.Injective (localAdjoint G.action kill sim))
  (detect : ∀ z ∈ Z A χ N O, tr z = 0 → z ∈ B A χ N O)

include tate detect in
theorem defect_necessary (h : Function.Injective (compactCup G sim)) :
    DefectTable G sim kill := by
  have ht := traced_injective G kill sim detect h
  obtain ⟨x,v,hp,hd⟩ := tests_projection _ (projection G) ht
  choose y hy using fun i => (placeBoundaries L N).mkQ_surjective (v i)
  refine ⟨_,x,y,?_,?_,?_⟩
  · intro j
    apply right_nondegenerate _ tate
    intro u
    rw [← connecting_traced,hy]
    exact hd _ (LinearMap.mem_ker.mp (projection_connecting G ⟨u,rfl⟩)) j
  · intro i j
    rw [hy,hp]
  · rw [exact_restriction]

variable [FiniteDimensional k (∀ v, LocalH2 G v)]
  (euler : 2 * (finrank k (PlaceH1 L N) + finrank k (∀ v, LocalH2 G v)) ≤
      2 * finrank k (H2 G) + finrank k (LocalH1 A L O))

include tate detect euler in
theorem image_necessary (h : Function.Injective (compactCup G sim)) :
    ImageTable G sim kill := by
  have ht := traced_injective G kill sim detect h
  have le := half_euler (connecting G) (projection G) (restrictionH2 G)
    (projection_connecting G) (projection_lift G) _ ht euler
  obtain ⟨x,y,pair⟩ := tests_image (localized G) _ tate
  refine ⟨_,x,y,pair,?_⟩
  rwa [exact_connecting]

include tate detect euler in
theorem compact_iff : Function.Injective (compactCup G sim) ↔
    ImageTable G sim kill ∧ DefectTable G sim kill :=
  ⟨fun h => ⟨image_necessary G sim kill tate detect euler h,
    defect_necessary G sim kill tate detect h⟩,
   fun h => compact_sufficient G sim kill tate h.1 h.2⟩

end Selmer.ArithDual.Audit
#print axioms Selmer.ArithDual.Audit.compact_iff
