import Bridge.GlobalDimension
import Bridge.AllPlaces

/-!
# From global and local defects to the actual archived ranks

At a global group, full coinduction from a Sylow subgroup is
balanced even when there are fixed vectors. At a local group,
the equalities are stated in arbitrary dimension, with a separate
degree factor. All three formulas use the continuous groups.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ECPoints.Global
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh Modularity.Def Modularity.Def.LocalEP
open Selmer Primitive ResidualRows ContinuousTail ContinuousFibre
open Function Module Representation
open scoped Topology

section Counts
variable {p : ℕ} [Fact p.Prime] {G V : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module (ZMod p) V] [Finite V] {μ : Representation (ZMod p) G V}
local notation "k" => ZMod p

omit [Finite V] in
theorem ker_eq (lc : IsLocallyConstant μ) :
    LinearMap.ker (Local.Euler.boundary lc) = μ.invariants :=
  Submodule.ext (Local.Euler.ker_boundary lc)

omit [Finite V] in
theorem first_finite (h : Finite (Z μ)) : Finite (PlaceH1 μ (𝓝)) := by
  have : Finite (placeCycles μ (𝓝)) := by rw [LocalCup.cycles_eq]; exact h
  unfold PlaceH1
  infer_instance

/-- The fixed-vector correction is essential. -/
theorem first_rank (h : Finite (Z μ)) (lc : IsLocallyConstant μ) :
    finrank k (PlaceH1 μ (𝓝)) + finrank k V =
    finrank k (Z μ) + finrank k μ.invariants := by
  have : Finite (placeCycles μ (𝓝)) := by rw [LocalCup.cycles_eq]; exact h
  have h₁ := (placeBoundaries μ (𝓝)).finrank_quotient_add_finrank
  have h₂ := (Local.Euler.boundary lc).finrank_range_add_finrank_ker
  have h₃ := (LinearEquiv.ofEq _ _ (LocalCup.cycles_eq μ)).finrank_eq
  rw [Local.Euler.range_boundary,ker_eq] at h₂
  unfold PlaceH1
  omega

variable {q : ℕ} [Fact q.Prime] [IsTopologicalGroup G]
  (b : Local.FieldBase p q G)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
  (sim : ∀ g x y, B (μ g x) (μ g y) = b.T g (B x y))

include sim in
theorem local_rank (m : MulCont (𝓝 : G → Filter G)) (a : LC₁ (𝓝) μ)
    (zero : D b.deg μ = 0) :
    finrank k (PlaceH1 μ (𝓝)) =
      2 * finrank k (Local.Tail.second m a) + b.deg * finrank k V := by
  have lc := (IsLocallyConstant.iff_eventually_eq _).mpr a
  have hr := first_rank (Local.Top.finiteZ b lc) lc
  have hi := (Local.Euler.fixedEquiv b B sim lc).finrank_eq.trans
    (Local.Top.top_dim b SESUpgrade.assemblyStep lc).symm
  rw [ker_eq] at hi
  rw [(Local.Tail.comparison m a).finrank_eq]
  rw [D,add_mul,one_mul,← Nat.cast_mul] at zero
  omega

end Counts

attribute [local instance] factInterp
variable {p : Nat.Primes} {G V : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module (ZMod p) V] [Finite V] {μ : Representation (ZMod p) G V}
local notation "k" => ZMod p

theorem defect_eq (h : Finite (Z μ)) (m : MulCont (𝓝 : G → Filter G))
    (a : LC₁ (𝓝) μ) :
    defect μ = 2 * ((finrank k (Local.Tail.second m a) : ℤ) + finrank k μ.invariants -
      finrank k (PlaceH1 μ (𝓝))) + finrank k V := by
  rw [defect,D,(Local.Tail.comparison m a).finrank_eq]
  push_cast
  have := first_rank h ((IsLocallyConstant.iff_eventually_eq _).mpr a)
  omega

theorem global_rank (h : Finite (Z μ)) (m : MulCont (𝓝 : G → Filter G))
    (a : LC₁ (𝓝) μ) (zero : defect μ = 0) :
    2 * finrank k (PlaceH1 μ (𝓝)) =
      2 * (finrank k (Local.Tail.second m a) + finrank k μ.invariants) + finrank k V := by
  rw [defect_eq h m a] at zero
  omega

namespace ScalarCounts
variable [IsTopologicalGroup G] [CompactSpace G]
  {w : G →* (ZMod p)ˣ} (C : ScalarCounts p w)
include C

theorem finite_first (a : LC₁ (𝓝) μ) : Finite (PlaceH1 μ (𝓝)) :=
  first_finite (C.finiteZ ((IsLocallyConstant.iff_eventually_eq _).mpr a))

theorem finite_second (m : MulCont (𝓝 : G → Filter G)) (a : LC₁ (𝓝) μ) :
    Finite (Local.Tail.second m a) := by
  have := (C.both ((IsLocallyConstant.iff_eventually_eq _).mpr a)).2
  exact Finite.of_injective _ (Local.Tail.comparison m a).injective

variable {Q : Type} [Group Q] [Finite Q] {q : G →* Q}

/-- The coset permutation of any inflated representation has defect zero. -/
theorem permute_zero (hq : IsLocallyConstant q) (sur : Surjective q)
    (hk : q.ker ≤ w.ker) (P : Sylow p Q) (ρ : Representation k Q V) :
    let := MulAction.compHom (Q ⧸ (P : Subgroup Q)) q
    defect (permute (ρ.comp q) (Q ⧸ (P : Subgroup Q))) = 0 := by
  let := MulAction.compHom (Q ⧸ (P : Subgroup Q)) q
  have eq : permute (ρ.comp q) (Q ⧸ (P : Subgroup Q)) =
      (permute ρ (Q ⧸ (P : Subgroup Q))).comp q := by
    ext g f x
    change ρ (q g) (f (q g⁻¹ • x)) = ρ (q g) (f ((q g)⁻¹ • x))
    rw [map_inv]
  exact (congrArg defect eq).trans (C.coset_zero hq sur hk P ρ)

/-- A version for the original coefficient module, requiring only that
the finite quotient records the action and the specified character. -/
theorem permute_balance (hq : IsLocallyConstant q) (sur : Surjective q)
    (hk : q.ker ≤ w.ker) (P : Sylow p Q) (hm : q.ker ≤ μ.ker) :
    let := MulAction.compHom (Q ⧸ (P : Subgroup Q)) q
    defect (permute μ (Q ⧸ (P : Subgroup Q))) = 0 := by
  let j := QuotientGroup.quotientKerEquivOfSurjective q sur
  let ρ := (QuotientGroup.lift q.ker μ hm).comp j.symm.toMonoidHom
  have e : ρ.comp q = μ := by
    apply MonoidHom.ext
    intro g
    change (QuotientGroup.lift q.ker μ hm) (j.symm (j g)) = μ g
    rw [j.symm_apply_apply]
    rfl
  rw [← e]
  exact C.permute_zero hq sur hk P ρ

end ScalarCounts
end ECPoints.Global


#print axioms ECPoints.Global.global_rank
#print axioms ECPoints.Global.local_rank
#print axioms ECPoints.Global.ScalarCounts.permute_balance
