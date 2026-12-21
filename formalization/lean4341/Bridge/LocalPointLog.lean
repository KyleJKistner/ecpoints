import Bridge.LocalPointIndex
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# An additive local logarithm from a strict chart over an ultrametric field

Choose a natural number q of positive valuation. On a small disk, the
rescaled coordinates of qⁿP form a Cauchy sequence. The limit is additive
and isometric, hence onto the coordinate ball by compactness. This argument
uses only strict differentiability at the identity, with no power series.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology

private theorem surjective_isometry {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → X} (h : Isometry f) : Function.Surjective f := by
  intro x
  by_contra hx
  have hn : (Set.range f)ᶜ ∈ 𝓝 x :=
    (isCompact_range h.continuous).isClosed.isOpen_compl.mem_nhds hx
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨y,_,φ,hφ,hlim⟩ := (isCompact_univ (X := X)).tendsto_subseq
    (x := fun n => f^[n] x) (fun _ => Set.mem_univ _)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε he
  have d : dist (f^[φ (N+1)] x) (f^[φ N] x) < ε := hN _ (Nat.le_succ _) _ le_rfl
  have iso (n : ℕ) (x y : X) : dist (f^[n] x) (f^[n] y) = dist x y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',h.dist_eq,ih]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt (hφ (Nat.lt_succ_self N))
  rw [hk,add_assoc,Function.iterate_add_apply,iso,Function.iterate_succ_apply'] at d
  exact hb (Metric.mem_ball.mpr d) ⟨_,rfl⟩

namespace Chart
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  {G : Type*} [AddCommGroup G] (c : Chart F G) {q : ℕ}

private lemma norm_of_close {x y : F} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have e : ‖x + -y‖ < max ‖x‖ ‖-y‖ := by
    rw [← sub_eq_add_neg,norm_neg]
    exact h.trans_le (le_max_right ..)
  simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max e

lemma sub_iso : ∀ᶠ z in 𝓝 (0 : F × F),
    ‖c.par (c.pt z.1 - c.pt z.2)‖ = ‖z.1 - z.2‖ := by
  let j : F × F → (F × F) × F × F := fun z => (z,z.2,z.2)
  have hc : Continuous j := by unfold j; fun_prop
  have h : Tendsto j (𝓝 0) (𝓝 (0,0)) := hc.tendsto _
  filter_upwards [h.eventually (c.strict.isLittleO.bound (by norm_num : (0:ℝ) < 1/2))]
    with z hz
  by_cases e : z.1 = z.2
  · simp [e,c.par_zero]
  apply norm_of_close
  have he : ‖c.par (c.pt z.1 - c.pt z.2) - (z.1 - z.2)‖ ≤
      1/2 * ‖z.1-z.2‖ := by
    simpa [j,c.par_zero,Prod.norm_def] using hz
  exact he.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr e)) (by norm_num))

lemma mul_iso (hq : (q:F) ≠ 0) : ∀ᶠ t in 𝓝 (0 : F),
    ‖c.par (q • c.pt t)‖ = ‖(q:F)‖ * ‖t‖ := by
  have hp := norm_pos_iff.mpr hq
  filter_upwards [(c.multiple q).velocity.hasDerivAt.isLittleO.bound (half_pos hp)] with t ht
  by_cases z : t = 0
  · simp [z, c.pt_zero, c.par_zero]
  simp only [c.pt_zero, smul_zero, c.par_zero, sub_zero, smul_eq_mul] at ht
  have hn : ‖c.par (q • c.pt t) - t * q‖ < ‖t * (q:F)‖ := by
    rw [norm_mul,mul_comm ‖t‖]
    exact ht.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hp) (norm_pos_iff.mpr z))
  simpa only [norm_mul,mul_comm] using norm_of_close hn

/-- Hypotheses achieved on arbitrarily small disks. -/
structure LogDisk (q : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  nz : (q:F) ≠ 0
  small : ‖(q:F)‖ < 1
  inverse : ∀ t, ‖t‖ ≤ r → c.par (c.pt t) = t
  scale : ∀ t, ‖t‖ ≤ r → ‖c.par (q • c.pt t)‖ = ‖(q:F)‖ * ‖t‖
  back : ∀ t s, ‖t‖ ≤ r → ‖s‖ ≤ r →
    c.pt (c.par (c.pt t - c.pt s)) = c.pt t - c.pt s
  distance : ∀ t s, ‖t‖ ≤ r → ‖s‖ ≤ r →
    ‖c.par (c.pt t - c.pt s)‖ = ‖t-s‖

lemma exists_logDisk (hq : (q:F) ≠ 0) (hs : ‖(q:F)‖ < 1)
    {p : F → Prop} (hp : ∀ᶠ t in 𝓝 (0 : F), p t) :
    ∃ r, c.LogDisk q r ∧ ∀ t, ‖t‖ ≤ r → p t := by
  obtain ⟨a,ha,h1⟩ := Metric.eventually_nhds_iff_ball.mp
    (c.left.and ((c.mul_iso hq).and hp))
  obtain ⟨b,hb,h2⟩ := Metric.eventually_nhds_iff_ball.mp (c.right.and c.sub_iso)
  let r := min a b / 2
  have hr : 0 < r := half_pos (lt_min ha hb)
  have h := lt_min_iff.mp (half_lt_self (lt_min ha hb))
  have f (t : F) (ht : ‖t‖ ≤ r) : t ∈ Metric.ball 0 a := by
    rw [Metric.mem_ball,dist_zero_right]
    exact ht.trans_lt h.1
  have g (x y : F) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : (x,y) ∈ Metric.ball (0 : F × F) b := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact (max_le hx hy).trans_lt h.2
  exact ⟨r, ⟨hr,hq,hs, fun _ ht => (h1 _ (f _ ht)).1,fun _ ht => (h1 _ (f _ ht)).2.1,
    fun _ _ hx hy => (h2 _ (g _ _ hx hy)).1, fun _ _ hx hy => (h2 _ (g _ _ hx hy)).2⟩,
    fun _ ht => (h1 _ (f _ ht)).2.2⟩

namespace LogDisk
variable {c} {r : ℝ} (D : c.LogDisk q r)

/-- The finite-index subgroup parametrized by the closed ball. -/
def group : AddSubgroup G :=
  AddSubgroup.ofSub {x | c.pt (c.par x) = x ∧ ‖c.par x‖ ≤ r}
    ⟨0, by simp [c.par_zero,c.pt_zero,D.pos.le]⟩ (by
      intro x hx y hy
      rw [← sub_eq_add_neg]
      have h := D.back _ _ hx.2 hy.2
      have e := D.distance _ _ hx.2 hy.2
      rw [hx.1,hy.1] at h e
      refine ⟨h,e.trans_le ?_⟩
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le hx.2 (by rw [norm_neg]; exact hy.2)))

lemma coord {x : G} (hx : x ∈ D.group) :
    c.pt (c.par x) = x ∧ ‖c.par x‖ ≤ r := hx

lemma contains {t : F} (h : ‖t‖ ≤ r) : c.pt t ∈ D.group :=
  ⟨congrArg c.pt (D.inverse _ h), (D.inverse _ h).symm ▸ h⟩

instance finiteIndex : D.group.FiniteIndex := by
  apply c.finite
  filter_upwards [Metric.closedBall_mem_nhds (0 : F) D.pos] with t ht
  exact D.contains (by simpa only [Metric.mem_closedBall,dist_zero_right] using ht)

lemma coord_scale (x : D.group) :
    ‖c.par (q • x.val)‖ = ‖(q:F)‖ * ‖c.par x.val‖ := by
  obtain ⟨e,h⟩ := D.coord x.property
  simpa only [e] using D.scale _ h

def term (x : D.group) (n : ℕ) := c.par ((q^n : ℕ) • x.val)

lemma norm_term (x : D.group) (n : ℕ) :
    ‖D.term x n‖ = ‖(q:F)‖^n * ‖c.par x.val‖ := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [term,pow_succ',mul_smul,pow_succ',mul_assoc,← ih]
    exact D.coord_scale ((q^n : ℕ) • x)

lemma term_zero (x : D.group) : Tendsto (D.term x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_term]
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) D.small).mul_const ‖c.par x.val‖

lemma point_term (x : D.group) (n : ℕ) :
    c.pt (D.term x n) = (q^n : ℕ) • x.val :=
  (D.coord (D.group.nsmul_mem x.property _)).1

def step (x : D.group) (n : ℕ) := D.term x n / (q:F)^n

lemma norm_step (x : D.group) (n : ℕ) :
    ‖D.step x n‖ = ‖c.par x.val‖ := by
  rw [step,norm_div,norm_term,norm_pow,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _
    (norm_ne_zero_iff.mpr D.nz))]

omit [IsUltrametricDist F] in
private lemma vanish {f : ℕ → F} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ‖f n‖ ≤ ε * b) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε/(b+1)) (by positivity)] with n hn
  rw [dist_zero_right]
  apply hn.trans_lt
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (lt_add_one _) hε

lemma differences_zero (x : D.group) :
    Tendsto (fun n => D.step x (n+1) - D.step x n) atTop (𝓝 0) := by
  apply vanish (div_nonneg (norm_nonneg (c.par x.val)) (norm_nonneg (q:F)))
  intro ε he
  have he' := (c.multiple q).velocity.hasDerivAt.isLittleO.bound he
  filter_upwards [(D.term_zero x).eventually he'] with n hn
  have rel : D.step x (n+1) - D.step x n =
      (D.term x (n+1) - D.term x n * (q:F)) / ((q:F)^n * q) := by
    rw [step,step,pow_succ,sub_div]
    rw [mul_div_mul_right _ _ D.nz]
  have e : c.par (q • c.pt (D.term x n)) = D.term x (n+1) := by
    rw [point_term,term,pow_succ',mul_smul]
  simp only [c.pt_zero,smul_zero,c.par_zero,sub_zero,smul_eq_mul,e] at hn
  rw [rel,norm_div,norm_mul,norm_pow,div_le_iff₀
    (mul_pos (pow_pos (norm_pos_iff.mpr D.nz) _) (norm_pos_iff.mpr D.nz))]
  rw [D.norm_term] at hn
  apply hn.trans_eq
  have hq := norm_ne_zero_iff.mpr D.nz
  field_simp

lemma cauchy (x : D.group) : CauchySeq (D.step x) := by
  let : NonarchimedeanAddGroup F := ⟨by
    intro V hV
    obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨IsUltrametricDist.ball_openAddSubgroup F hs,h⟩⟩
  exact NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero (D.differences_zero x)

lemma sub_limit (x y : D.group) :
    Tendsto (fun n => D.step (x-y) n - (D.step x n - D.step y n)) atTop (𝓝 0) := by
  apply vanish (b := max ‖c.par x.val‖ ‖c.par y.val‖) (le_max_of_le_left (norm_nonneg _))
  intro ε he
  have h := (D.term_zero x).prodMk_nhds (D.term_zero y)
  filter_upwards [h.eventually (c.sub_error he)] with n hn
  have e : c.par (c.pt (D.term x n) - c.pt (D.term y n)) = D.term (x-y) n := by
    rw [point_term,point_term,← smul_sub]
    rfl
  change ‖c.par (c.pt (D.term x n) - c.pt (D.term y n)) -
    (D.term x n - D.term y n)‖ ≤ ε * max ‖D.term x n‖ ‖D.term y n‖ at hn
  rw [e,norm_term,norm_term,← mul_max_of_nonneg _ _ (pow_nonneg (norm_nonneg _) _)] at hn
  rw [step,step,step,← sub_div,← sub_div,norm_div,norm_pow,
    div_le_iff₀ (pow_pos (norm_pos_iff.mpr D.nz) _)]
  exact hn.trans_eq (by ring)

section Complete
variable [CompleteSpace F]

def limit (x : D.group) : F := (cauchySeq_tendsto_of_complete (D.cauchy x)).choose

lemma converges (x : D.group) : Tendsto (D.step x) atTop (𝓝 (D.limit x)) :=
  (cauchySeq_tendsto_of_complete (D.cauchy x)).choose_spec

lemma limit_sub (x y : D.group) : D.limit (x-y) = D.limit x - D.limit y :=
  sub_eq_zero.mp (tendsto_nhds_unique
    ((D.converges (x-y)).sub ((D.converges x).sub (D.converges y))) (D.sub_limit x y))

/-- Logarithm on the finite-index subgroup. -/
def log : D.group →+ F := AddMonoidHom.mk' D.limit fun x y => by
  rw [← sub_eq_iff_eq_add,← D.limit_sub,add_sub_cancel_right]

lemma log_tendsto (x : D.group) : Tendsto (D.step x) atTop (𝓝 (D.log x)) :=
  D.converges x

lemma norm_log (x : D.group) : ‖D.log x‖ = ‖c.par x.val‖ :=
  tendsto_nhds_unique (D.log_tendsto x).norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (D.norm_step x n).symm))

lemma injective : Function.Injective D.log := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have e := D.norm_log x
  rw [hx,norm_zero] at e
  apply Subtype.ext
  exact (D.coord x.property).1.symm.trans (by rw [norm_eq_zero.mp e.symm,c.pt_zero]; rfl)

/-- Every compatible scalar action commutes with the logarithm.
The two containment hypotheses are membership in the small disk. -/
lemma natural (a : G →+ G) (s : F →+* F) (hs : Continuous s)
    (ha : ∀ x, c.par (a x) = s (c.par x))
    (x y : D.group) (he : y.val = a x.val) : D.log y = s (D.log x) := by
  refine tendsto_nhds_unique (D.log_tendsto y)
    (((hs.tendsto _).comp (D.log_tendsto x)).congr' ?_)
  exact Eventually.of_forall fun n => by
    simp only [Function.comp_apply,step,term,he,← map_nsmul,ha,map_div₀,map_pow,map_natCast]

end Complete

section Proper
variable [ProperSpace F]

/-- On the coordinate ball, taking the logarithm preserves distances. -/
def onBall (x : Metric.closedBall (0:F) r) : Metric.closedBall (0:F) r :=
  let p : D.group := ⟨c.pt x.val,D.contains (by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property)⟩
  ⟨D.log p,by rw [Metric.mem_closedBall,dist_zero_right,norm_log]; exact (D.coord p.property).2⟩

lemma log_isometry : Isometry D.onBall := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  have hx : ‖x.val‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
  have hy : ‖y.val‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using y.property
  change dist (D.log ⟨c.pt x.val,D.contains hx⟩) (D.log ⟨c.pt y.val,D.contains hy⟩) =
    dist x.val y.val
  rw [dist_eq_norm,dist_eq_norm,← map_sub,D.norm_log]
  exact D.distance _ _ hx hy

lemma range_log : Set.range D.log = Metric.closedBall (0:F) r := by
  have : CompactSpace (Metric.closedBall (0:F) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,norm_log]
    exact (D.coord x.property).2
  · intro hy
    obtain ⟨x,hx⟩ := surjective_isometry D.log_isometry ⟨y,hy⟩
    exact ⟨_,congrArg Subtype.val hx⟩

lemma opens : Set.range D.log ∈ 𝓝 0 := by
  rw [range_log]
  exact Metric.closedBall_mem_nhds _ D.pos

end Proper
end LogDisk
end Chart
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Chart.exists_logDisk
#print axioms ECPoints.PadicChart.Chart.LogDisk.log
#print axioms ECPoints.PadicChart.Chart.LogDisk.natural
#print axioms ECPoints.PadicChart.Chart.LogDisk.range_log
