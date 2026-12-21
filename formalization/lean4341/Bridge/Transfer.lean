import Bridge.EulerRank

/-!
# Restriction to an open normal subgroup of invertible index

The explicit inverse on H¹ uses a transversal and an average. Local
constancy is checked at the level of functions on the topological group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

namespace ECPoints.Local.Euler
open OAI.NumberTheory.Transcendence Arith.LocalCoh
open Representation Function Module
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {N : Subgroup G} [N.Normal]
  {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {μ : Representation (ZMod p) G V}
local notation "k" => ZMod p

/-- Lift a crossed homomorphism fixed by conjugation. -/
theorem extend (op : IsOpen (N : Set G)) (hi : ¬ p ∣ N.index)
    (f : N → V) (lc : IsLocallyConstant f) (add : ∀ x y, f (x*y) = f x + f y)
    (eq : ∀ g n, f (conjugate g n) = μ g (f n)) :
    ∃ z : Z μ, ∀ n : N, z.val n = f n := by
  have : N.FiniteIndex := Subgroup.finiteIndex_iff.mpr (fun h => hi (h ▸ dvd_zero _))
  let _ := Fintype.ofFinite (G ⧸ N)
  let M : k := (Fintype.card (G ⧸ N) : k)
  have hm : M ≠ 0 := by
    rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card] at hi
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp hi
  let π := QuotientGroup.mk' N
  choose s hs using QuotientGroup.mk'_surjective N
  let c (g : G) (t : G ⧸ N) : N :=
    ⟨g * s t * (s (π g * t))⁻¹,by
      apply (QuotientGroup.eq_one_iff _).mp
      change π (g * s t * (s (π g * t))⁻¹) = 1
      simp only [π,map_mul,map_inv,hs,mul_inv_cancel]⟩
  have cc (t : G ⧸ N) : Continuous (fun g => c g t) := by
    have := QuotientGroup.discreteTopology op
    have hπ : Continuous π := QuotientGroup.continuous_mk
    have ht := (continuous_of_discreteTopology (f := s)).comp (hπ.mul (continuous_const (y := t)))
    exact ((continuous_id.mul (continuous_const (y := s t))).mul ht.inv).subtype_mk _
  have sub (g h : G) (t : G ⧸ N) :
      c (g*h) t = conjugate g (c h t) * c g (π h * t) := by
    apply Subtype.ext
    simp only [c,conjugate,Subgroup.coe_mul,map_mul,mul_assoc]
    group
  let F (g : G) := ∑ t, f (c g t)
  have lF : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have h : ∀ᶠ x in 𝓝 g, ∀ t, f (c x t) = f (c g t) :=
      Filter.eventually_all.mpr fun t =>
        (IsLocallyConstant.iff_eventually_eq _).mp (lc.comp_continuous (cc t)) g
    exact h.mono fun _ he => Finset.sum_congr rfl fun t _ => he t
  refine ⟨⟨fun g => M⁻¹ • F g,lF.comp (M⁻¹ • ·),?_⟩,?_⟩
  · intro g h
    have e : F (g*h) = μ g (F h) + F g := by
      have re := Equiv.sum_comp (Equiv.mulLeft (π h)) (fun t => f (c g t))
      change ∑ t, f (c g (π h * t)) = F g at re
      unfold F
      simp only [sub,add,eq,Finset.sum_add_distrib,← map_sum]
      rw [re]
    change M⁻¹ • F (g*h) = μ g (M⁻¹ • F h) + M⁻¹ • F g
    rw [e,smul_add,map_smul]
  · intro n
    have hp : π n.val = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
    have h (t : G ⧸ N) : c n.val t = n := by
      apply Subtype.ext
      change n.val * s t * (s (π n.val * t))⁻¹ = n.val
      rw [hp,one_mul,mul_inv_cancel_right]
    have e : F n.val = M • f n := by
      simp only [F,h,Finset.sum_const,Finset.card_univ,M,Nat.cast_smul_eq_nsmul]
    exact (congrArg (M⁻¹ • ·) e).trans (inv_smul_smul₀ hm _)

end ECPoints.Local.Euler
#print axioms ECPoints.Local.Euler.extend
