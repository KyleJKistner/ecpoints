import GramAudit
import SelmerAudit

/-!
# Witnesses for the two cup product injectivity inputs

For the compact cup the hard tests are indexed by the size of the
kernel of degree-two restriction, not by the size of global H¹. The
witnesses on the right are global 1-cocycles with trivial localization.
Neither the dimension bounds nor the arithmetic witnesses are assumed
to be available automatically.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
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

section Place
open ScalarRealization
variable (act : LC₁ N L) (H : Conditions χ N)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One finite matrix per place. The invariant map need not be injective. -/
theorem local_of_matrix [FiniteDimensional k (PlaceH1 L N)]
    (I : H.H2 →ₗ[k] k) (x y : ι → placeCycles L N)
    (pair : ∀ i j, I (H.cls (localCycle act sim (x i) (y j))) =
       if i = j then 1 else 0)
    (upper : finrank k (PlaceH1 L N) ≤ Fintype.card ι) :
    Function.Injective (localCup act H sim) :=
  pair_injective _ I (fun i => (placeBoundaries L N).mkQ (x i))
    (fun j => (placeBoundaries L N).mkQ (y j)) pair upper
end Place

/-- Computing the traced pairing on the exact image of the connecting map. -/
theorem connecting_traced (x : LocalH1 A L O) (y : placeCycles L N) :
    traced G kill sim (connecting G x) ((placeBoundaries L N).mkQ y) =
    localAdjoint G.action kill sim x (localized G y) := by
  obtain ⟨a,rfl⟩ := (localBoundaries A L O).mkQ_surjective x
  exact (connecting_cup G sim kill a y).symm

/-- The localized witnesses do not need to be known to form a basis. -/
theorem half_of_tests [FiniteDimensional k (LocalH1 A L O)]
    {J : Type*} [Fintype J] [DecidableEq J] (u : J → placeCycles L N) (v : J → LocalH1 A L O)
    (pair : ∀ i j, localAdjoint G.action kill sim (localized G (u i)) (v j) =
      if i = j then 1 else 0)
    (upper : finrank k (LocalH1 A L O) ≤ 2 * Fintype.card J) :
    finrank k (LocalH1 A L O) ≤ 2 * finrank k (LinearMap.range (localized G)) :=
  upper.trans (Nat.mul_le_mul_left _ (image_of_tests (localized G)
     (testMap (localAdjoint G.action kill sim) LinearMap.id v) u pair))

/-- Hard tests indexed only by the dimension bound on the H² defect. -/
theorem compact_of_tests [FiniteDimensional k (LocalH1 A L O)] [FiniteDimensional k (H2 G)]
    (tate : Function.Injective (localAdjoint G.action kill sim))
    (half : finrank k (LocalH1 A L O) ≤ 2 * finrank k (LinearMap.range (localized G)))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → CompactH2 G) (y : ι → placeCycles L N)
    (zero : ∀ j, localized G (y j) = 0)
    (pair : ∀ i j, traced G kill sim (x i) ((placeBoundaries L N).mkQ (y j)) =
      if i = j then 1 else 0)
    (upper : finrank k (LinearMap.ker (restrictionH2 G)) ≤ Fintype.card ι) :
    Function.Injective (compactCup G sim) := by
  let T := testMap (compactCup G sim) (traceClass kill)
    (fun i => (placeBoundaries L N).mkQ (y i))
  have desc : LinearMap.ker (projection G) ≤ LinearMap.ker T := by
    rw [exact_projection]
    rintro _ ⟨a,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change traced G kill sim (connecting G a) ((placeBoundaries L N).mkQ (y i)) = 0
    rw [connecting_traced,zero,map_zero]
  have bound : finrank k (LinearMap.range (projection G)) ≤ Fintype.card ι := by
    rw [exact_restriction]
    exact upper
  have hd := detect_projection (projection G) T desc x pair bound
  intro a b h
  have he : compactCup G sim (a-b) = 0 := by rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  apply radical_over_zero G sim kill tate half _ he
  apply LinearMap.mem_ker.mp
  apply hd
  apply LinearMap.mem_ker.mpr
  funext i
  simp only [T,testMap_apply,he,LinearMap.zero_apply,map_zero,Pi.zero_apply]

end Selmer.ArithDual.Audit

#print axioms Selmer.ArithDual.Audit.local_of_matrix
#print axioms Selmer.ArithDual.Audit.half_of_tests
#print axioms Selmer.ArithDual.Audit.compact_of_tests
