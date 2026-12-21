import Bridge.ProcyclicSamplingRandomize
import OAI.NumberTheory.RankCircuits.XL.North.Tide

/-!
# Independent control of every good radical away from p

At the prime r, the OAI tame character is surjective and reads the
inertia action on the chosen root of r. This coordinate can therefore
be adjusted freely even with the action on E[p] and all other coordinates
fixed. No condition on the residual image order or on the other primes
is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical


open Record.Kummer
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n k : ℕ) (hk : k ≤ n+1) (T : Finset Nat.Primes)

abbrev movable := (special E p n).ker.map (labels p n k hk T)
abbrev Root := rootsOfUnity (p.val ^ k) QB

theorem tame_root (q : Nat.Primes) (hq : q ≠ p) (z : Root p k) :
    ∃ g ∈ inertia q, loc q g (Mode.root p k q) =
      (z.val : QB) * Mode.root p k q := by
  have hn := other_ndvd hq.symm k
  obtain ⟨g,hg,he⟩ := tame_onto hn (coordinate (p.val ^ k) z).toAdd
  have hr : via q (Mode.root p k q) ^ (p.val ^ k) = (q.val : QL q) := by
    rw [← map_pow,Mode.root_pow,map_natCast]
  refine ⟨g,hg,(via q).injective ?_⟩
  rw [via_loc,map_mul,← coordinate_eq (p.val ^ k) z,map_pow]
  exact (tame_eq_iff hg hn hr).mp he

theorem single_movable (i : T) (hne : i.val ≠ p) (hg : Ramification.Good E i.val)
    (v : Root p k) :
    Pi.mulSingle i v ∈ movable E p n k hk T := by
  obtain ⟨g,hgi,hv⟩ := tame_root p k i.val hne v
  let u : BaseGal p n := ⟨loc i.val g,by
    rw [BaseGal,cut_fixing _ (level_lc p n),MonoidHom.mem_ker]
    exact level_unram p i.val n hne hgi⟩
  refine ⟨u,MonoidHom.mem_ker.mpr ?_,?_⟩
  · rw [← map_one (special E p n),special_iff]
    exact (residual_unram E p i.val hne hg hgi).trans (map_one _).symm
  · funext j
    have hn := radical_nonzero (fun r => r) (Mode.root p k) (Mode.root_pow p k) j.val
    apply Subtype.ext
    apply Units.ext
    rw [labels_apply,div_eq_iff hn]
    by_cases h : j = i
    · subst j
      rw [Pi.mulSingle_eq_same]
      exact hv
    · rw [Pi.mulSingle_eq_of_ne h]
      have he : j.val ≠ i.val := fun e => h (Subtype.ext e)
      have hr : ¬ i.val.val ∣ j.val.val := by simpa using other_ndvd he 1
      rw [show ((1 : Root p k).val : QB) = 1 from rfl,one_mul]
      exact inertia_radical _ (Mode.root_pow p k j.val) i.val (other_ndvd hne.symm k) hr hgi

theorem good_movable (v : Vector p k T)
    (hs : ∀ i : T, v i ≠ 1 → i.val ≠ p ∧ Ramification.Good E i.val) :
    v ∈ movable E p n k hk T := by
  rw [← Finset.univ_prod_mulSingle v]
  apply Subgroup.prod_mem
  intro i _
  by_cases h : v i = 1
  · rw [h,Pi.mulSingle_one]
    exact Subgroup.one_mem _
  exact single_movable E p n k hk T i (hs i h).1 (hs i h).2 _

include hk in
theorem common_good (hp : 3 ≤ p.val)
    (hs : ∀ q ∈ T, q ≠ p ∧ Ramification.Good E q) :
    common E p n k T = cut (level p n) := by
  rw [common_eq_iff E p n k T hk hp]
  exact top_unique (fun v _ => good_movable E p n k hk T v (fun i _ => hs _ i.property))

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.tame_root
#print axioms ECPoints.Curve.Sampling.single_movable
#print axioms ECPoints.Curve.Sampling.good_movable
#print axioms ECPoints.Curve.Sampling.common_good
