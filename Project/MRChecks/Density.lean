import MRChecks.Limit
import MRChecks.Windows

/-!
# Density from finite-conductor hypotheses

The filter may for example be atTop on the positive integers. All
choices of dimensions and precision precede the limit along the filter.
The hypotheses are about weighted finite samples, tightness up to a
finite cover, and the records obtainable along a subsequence. There is
no assumed positive lower bound on the size of any refinement.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Density

open Filter MRChecks.Windows
open scoped Topology

variable {X : Type} (f : Filter X) (p : ℕ) [Fact p.Prime]

/-- For a fixed candidate lattice a gap of the indicated size permits
the array construction. Its mass in the limit can be any lower bound
that holds frequently. -/
def Arrays {d : ℕ} (s : X → Slice d) (colors cap l : ℕ) : Prop :=
  ∀ M b : ℕ, ∀ a : ℝ, 0 < a →
    (∃ᶠ x in f, a ≤ kept (s x) b (upper colors l M b)) →
      Limit.Realized p (schedule colors l M b) cap a

omit [Fact p.Prime] in
theorem chooseScales (a : ℝ) (ha : 0 < a) (cap : ℕ) :
    ∃ M : ℕ, cap ≤ M ∧ 1/((p:ℝ)-1) < a * ((M:ℝ) - cap) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/((p:ℝ)-1) / a)
  refine ⟨n+cap,by omega,?_⟩
  rw [Nat.cast_add,add_sub_cancel_right, mul_comm]
  exact (div_lt_iff₀ ha).mp hn

theorem negligible (hp : 2 < p) {d colors cap l : ℕ}
    (s : X → Slice d) (data : Arrays f p s colors cap l) :
    Tendsto (fun x => mass (s x)) f (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a ha => Eventually.of_forall (fun x => ha.trans_le (nonneg (s x))),?_⟩
  intro ε hε
  obtain ⟨M,large,big⟩ := chooseScales p _ (half_pos hε) cap
  have all (b : ℕ) : ∀ᶠ x in f, kept (s x) b (upper colors l M b) < ε/2 := by
    by_contra h
    have freq : ∃ᶠ x in f, ε/2 ≤ kept (s x) b (upper colors l M b) := by
      simpa only [Filter.Frequently,not_le] using h
    have lim := data M b _ (half_pos hε) freq
    exact big.not_ge (Limit.bound p _ cap hp lim large)
  let lo := cut colors l M
  let hi := fun i => upper colors l M (lo i)
  have common : ∀ᶠ x in f, ∀ i ∈ Finset.range (2*(d+1)), kept (s x) (lo i) (hi i) < ε/2 :=
    (eventually_all_finset _).mpr (fun i _ => all (lo i))
  filter_upwards [common] with x hx
  exact (small (s x) lo hi (separated colors l M) _ hx).trans_eq (add_halves ε)

/-- The finite list of rational summands and candidate stable lattices
may be chosen after trimming by a prescribed tolerance. The comparison
factor accounts for the ambient product space of all local labels. -/
structure Reduction (bad : X → ℝ) (ε : ℝ) where
  choices : Type
  [finite : Fintype choices]
  d : choices → ℕ
  s : ∀ t, X → Slice (d t)
  array : ∀ t, ∃ colors cap l, Arrays f p (s t) colors cap l
  factor : ℝ
  cover : ∀ᶠ x in f, bad x ≤ ε + factor * ∑ t, mass (s t x)

attribute [instance] Reduction.finite

theorem vanish (hp : 2 < p) (bad : X → ℝ) (pos : ∀ᶠ x in f, 0 ≤ bad x)
    (hyp : ∀ ε : ℝ, 0 < ε → Nonempty (Reduction f p bad ε)) :
    Tendsto bad f (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a ha => pos.mono (fun _ h => ha.trans_le h),?_⟩
  intro ε hε
  obtain ⟨A⟩ := hyp _ (half_pos hε)
  have each (t : A.choices) : Tendsto (fun x => mass (A.s t x)) f (𝓝 0) := by
    obtain ⟨_,_,_,arr⟩ := A.array t
    exact negligible f p hp _ arr
  have hsum : Tendsto (fun x => ∑ t, mass (A.s t x)) f (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => each i)
  have vanish : Tendsto (fun x => A.factor * ∑ t, mass (A.s t x)) f (𝓝 0) := by
    simpa using hsum.const_mul A.factor
  filter_upwards [A.cover,vanish.eventually (gt_mem_nhds (half_pos hε))] with x hx small
  exact hx.trans_lt ((add_lt_add_right small _).trans_eq (add_halves ε))

/-- Full point-group stability follows if the residual discrepancy in
equal-rank fields is negligible. -/
theorem one (hp : 2 < p) (rank equal remainder : X → ℝ)
    (pos : ∀ᶠ x in f, 0 ≤ rank x)
    (hyp : ∀ ε : ℝ, 0 < ε → Nonempty (Reduction f p rank ε))
    (division : Tendsto remainder f (𝓝 0))
    (count : ∀ᶠ x in f, 1 - (rank x + remainder x) ≤ equal x ∧ equal x ≤ 1) :
    Tendsto equal f (𝓝 1) := by
  have h := (vanish f p hp rank pos hyp).add division
  have bound : Tendsto (fun x => 1 - (rank x + remainder x)) f (𝓝 1) := by
    simpa using h.const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' bound tendsto_const_nhds
    (count.mono (fun _ h => h.1)) (count.mono (fun _ h => h.2))

end MRChecks.Density
#print axioms MRChecks.Density.one
