import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Index of multiplication from a one-dimensional local chart

The chart need only be defined near zero. There is no topology on the
ambient group. The finite-index condition is imposed just on subgroups
whose preimage in the local chart is a neighbourhood of zero.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ECPoints.PadicChart

open Filter Topology
variable {G : Type*} [AddCommGroup G]

/-- Propagate a multiplier index across a subgroup of finite index.
This also proves finiteness of the ambient torsion subgroup. -/
theorem transfer (U : AddSubgroup G) [U.FiniteIndex] (m : G →+ G)
    (hm : U.map m ≤ U) (ht : ∀ x ∈ U, m x = 0 → x = 0) :
    Finite m.ker ∧ m.range.index = (U.map m).relIndex U * Nat.card m.ker := by
  have inter : U ⊓ m.ker = ⊥ := by
    apply bot_unique
    intro x hx
    exact ht x hx.1 hx.2
  have h := AddSubgroup.relIndex_mul_index
    (show U ≤ U ⊔ m.ker from le_sup_left)
  rw [AddSubgroup.relIndex_sup_left] at h
  have ne := AddSubgroup.FiniteIndex.index_ne_zero (H := U)
  have k := AddSubgroup.relIndex_inf_mul_relIndex U m.ker m.ker
  rw [inf_idem, AddSubgroup.relIndex_self, mul_one, inter,
    AddSubgroup.relIndex_bot_left] at k
  rw [k] at h
  have h' : Nat.card m.ker * (U ⊔ m.ker).index ≠ 0 := h.symm ▸ ne
  refine ⟨Nat.finite_of_card_ne_zero (left_ne_zero_of_mul h'), ?_⟩
  apply Nat.mul_right_cancel (Nat.pos_of_ne_zero (right_ne_zero_of_mul h'))
  rw [mul_assoc, h, AddSubgroup.relIndex_mul_index hm, AddSubgroup.index_map, mul_comm]

/-- A local chart centered at the identity in an additive group. -/
structure Chart (F : Type*) [NontriviallyNormedField F] (A : Type*) [AddCommGroup A] where
  pt : F → A
  par : A → F
  pt_zero : pt 0 = 0
  par_zero : par 0 = 0
  left : ∀ᶠ t in 𝓝 (0 : F), par (pt t) = t
  right : ∀ᶠ z in 𝓝 (0 : F × F), pt (par (pt z.1 - pt z.2)) = pt z.1 - pt z.2
  strict : HasStrictFDerivAt (fun z : F × F => par (pt z.1 - pt z.2))
    (ContinuousLinearMap.fst F F F - ContinuousLinearMap.snd F F F) 0
  finite : ∀ U : AddSubgroup A, (∀ᶠ t in 𝓝 (0 : F), pt t ∈ U) → U.FiniteIndex

namespace Chart
open ContinuousLinearMap
variable {F : Type*} [NontriviallyNormedField F] (c : Chart F G)

/-- A curve in the group with a specified velocity in the chart. -/
structure Path (u : F → G) (a : F) : Prop where
  start : u 0 = 0
  localizes : ∀ᶠ t in 𝓝 (0 : F), c.pt (c.par (u t)) = u t
  velocity : HasStrictDerivAt (fun t => c.par (u t)) a 0

variable {c} {u v : F → G} {a b : F}

lemma Path.sub (hu : c.Path u a) (hv : c.Path v b) :
    c.Path (fun t => u t - v t) (a - b) := by
  let j := fun t => (c.par (u t), c.par (v t))
  have hj := hu.velocity.hasStrictFDerivAt.prodMk hv.velocity.hasStrictFDerivAt
  have h0 : j 0 = 0 := by simp [j, hu.start, hv.start, c.par_zero]
  refine ⟨by simp [hu.start,hv.start],?_,?_⟩
  · have hc : Tendsto j (𝓝 0) (𝓝 0) := h0 ▸ (show ContinuousAt j 0 from hj.continuousAt)
    filter_upwards [hc.eventually c.right,hu.localizes,hv.localizes] with t h ht ht'
    simpa only [j,ht,ht'] using h
  · have hs := c.strict
    rw [← h0] at hs
    have hd := (hs.comp 0 hj).hasStrictDerivAt
    simp only [comp_apply, sub_apply, prod_apply, toSpanSingleton_apply,
      one_smul] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [hu.localizes,hv.localizes] with t ht ht'
    simp only [j,ht,ht']

variable (c)

lemma base : c.Path c.pt 1 :=
  ⟨c.pt_zero, c.left.mono fun _ h => congrArg c.pt h,
    (hasStrictDerivAt_id _).congr_of_eventuallyEq (c.left.mono fun _ h => h.symm)⟩

lemma origin : c.Path (fun _ => 0) 0 :=
  ⟨rfl,Eventually.of_forall fun _ => by rw [c.par_zero,c.pt_zero],hasStrictDerivAt_const _ _⟩

lemma multiple (n : ℕ) : c.Path (fun t => n • c.pt t) (n : F) := by
  induction n with
  | zero => simpa using c.origin
  | succ n ih => simpa [succ_nsmul, sub_neg_eq_add] using ih.sub (c.origin.sub c.base)

lemma sub_error {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 (0 : F × F),
      ‖c.par (c.pt z.1 - c.pt z.2) - (z.1 - z.2)‖ ≤ r * max ‖z.1‖ ‖z.2‖ := by
  simpa [c.par_zero, Prod.norm_def] using c.strict.hasFDerivAt.isLittleO.bound hr

section Padic
variable {q : ℕ} [Fact q.Prime] (B : Chart ℚ_[q] G)

/-- The coordinate of multiplication by n is an exact norm scaling locally. -/
lemma multiple_norm (n : ℕ) (hn : n ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℚ_[q]), ‖B.par (n • B.pt t)‖ = ‖(n : ℚ_[q])‖ * ‖t‖ := by
  have hp : (0 : ℝ) < ‖(n : ℚ_[q])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn)
  have e := (B.multiple n).velocity.hasDerivAt.isLittleO.bound (half_pos hp)
  filter_upwards [e] with t ht
  by_cases z : t = 0
  · simp [z, B.pt_zero, B.par_zero]
  simp only [B.pt_zero, smul_zero, B.par_zero, sub_zero, smul_eq_mul] at ht
  have hs : ‖B.par (n • B.pt t) + -(t * n)‖ < ‖-(t * (n : ℚ_[q]))‖ := by
    rw [norm_neg, norm_mul, mul_comm ‖t‖, ← sub_eq_add_neg]
    exact lt_of_le_of_lt ht (mul_lt_mul_of_pos_right (half_lt_self hp) (norm_pos_iff.mpr z))
  simpa [norm_mul,mul_comm] using Padic.norm_eq_of_norm_add_lt_right hs

lemma multiple_open (n : ℕ) (hn : n ≠ 0) :
    ∀ᶠ y in 𝓝 (0 : ℚ_[q]), ∃ t, B.pt y = n • B.pt t ∧ ‖y‖ = ‖(n : ℚ_[q])‖ * ‖t‖ := by
  have e := (B.multiple n).velocity.map_nhds_eq (Nat.cast_ne_zero.mpr hn)
  simp only [B.pt_zero,smul_zero,B.par_zero] at e
  have h := image_mem_map (m := fun t => B.par (n • B.pt t))
    (((B.multiple n).localizes).and (B.multiple_norm n hn))
  rw [e] at h
  filter_upwards [h] with y hy
  obtain ⟨t, ⟨ht,ht'⟩,rfl⟩ := hy
  exact ⟨t,ht,ht'⟩

/-- Properties obtained by taking a sufficiently small closed coordinate ball. -/
structure Good (n : ℕ) (u : ℚ_[q]) : Prop where
  nz : 0 < ‖u‖
  inverse : ∀ t, ‖t‖ ≤ ‖u‖ → B.par (B.pt t) = t
  scale : ∀ t, ‖t‖ ≤ ‖u‖ → ‖B.par (n • B.pt t)‖ = ‖(n : ℚ_[q])‖ * ‖t‖
  onto : ∀ y, ‖y‖ ≤ ‖u‖ → ∃ t, B.pt y = n • B.pt t ∧ ‖y‖ = ‖(n : ℚ_[q])‖ * ‖t‖
  back : ∀ x y, ‖x‖ ≤ ‖u‖ → ‖y‖ ≤ ‖u‖ →
    B.pt (B.par (B.pt x - B.pt y)) = B.pt x - B.pt y
  err : ∀ x y, ‖x‖ ≤ ‖u‖ → ‖y‖ ≤ ‖u‖ →
    ‖B.par (B.pt x - B.pt y) - (x - y)‖ ≤ ‖(n : ℚ_[q])‖ * ‖u‖

lemma exists_good (n : ℕ) (hn : n ≠ 0) : ∃ u, B.Good n u := by
  have hn' := norm_pos_iff.mpr (Nat.cast_ne_zero (R := ℚ_[q]) |>.mpr hn)
  obtain ⟨a,ha,h1⟩ := Metric.eventually_nhds_iff_ball.mp
    (B.left.and ((B.multiple_norm n hn).and (B.multiple_open n hn)))
  obtain ⟨b,hb,h2⟩ := Metric.eventually_nhds_iff_ball.mp (B.right.and (B.sub_error hn'))
  obtain ⟨u,hu,hub⟩ := NormedField.exists_norm_lt ℚ_[q] (lt_min ha hb)
  have f (t : ℚ_[q]) (ht : ‖t‖ ≤ ‖u‖) : t ∈ Metric.ball 0 a := by
    rw [Metric.mem_ball,dist_zero_right]
    exact ht.trans_lt (lt_min_iff.mp hub).1
  have g (x y : ℚ_[q]) (hx : ‖x‖ ≤ ‖u‖) (hy : ‖y‖ ≤ ‖u‖) :
      (x,y) ∈ Metric.ball (0 : ℚ_[q] × ℚ_[q]) b := by
    rw [Metric.mem_ball,dist_zero_right, Prod.norm_def]
    exact (max_le hx hy).trans_lt (lt_min_iff.mp hub).2
  exact ⟨u, hu, fun t h => (h1 _ (f _ h)).1, fun t h => (h1 _ (f _ h)).2.1,
    fun y h => (h1 _ (f _ h)).2.2, fun x y h k => (h2 _ (g _ _ h k)).1,
    fun x y h k => (h2 _ (g _ _ h k)).2.trans
      (mul_le_mul_of_nonneg_left (max_le h k) hn'.le)⟩

namespace Good
variable {B} {n : ℕ} {u : ℚ_[q]} (D : B.Good n u)

private lemma norm_n_le : ‖(n : ℚ_[q])‖ ≤ 1 := by
  simpa only [Int.cast_natCast] using Padic.norm_int_le_one (p := q) n

/-- The small closed ball in point coordinates. -/
def disk : AddSubgroup G :=
  AddSubgroup.ofSub {P | B.pt (B.par P) = P ∧ ‖B.par P‖ ≤ ‖u‖}
    ⟨0, by simp [B.par_zero,B.pt_zero]⟩ (by
      intro x hx y hy
      rw [← sub_eq_add_neg]
      have h := D.back _ _ hx.2 hy.2
      have k := D.err _ _ hx.2 hy.2
      rw [hx.1,hy.1] at h k
      refine ⟨h,?_⟩
      have kl := k.trans (mul_le_of_le_one_left (norm_nonneg u) (norm_n_le (n := n)))
      have hs : ‖B.par x - B.par y‖ ≤ ‖u‖ := by
        rw [sub_eq_add_neg]
        exact (Padic.nonarchimedean ..).trans (max_le hx.2 (by rw [norm_neg]; exact hy.2))
      exact (show ‖B.par (x-y)‖ ≤ ‖u‖ by
        simpa only [sub_add_cancel] using
          (Padic.nonarchimedean _ _).trans (max_le kl hs)))

lemma in_disk {x : G} (hx : x ∈ D.disk) :
    B.pt (B.par x) = x ∧ ‖B.par x‖ ≤ ‖u‖ := hx

lemma contains {t : ℚ_[q]} (h : ‖t‖ ≤ ‖u‖) : B.pt t ∈ D.disk := by
  exact ⟨congrArg B.pt (D.inverse _ h), (D.inverse _ h).symm ▸ h⟩

instance finiteIndex : D.disk.FiniteIndex := by
  apply B.finite
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℚ_[q]) D.nz] with t ht
  exact D.contains (by simpa [Metric.mem_closedBall] using ht)

lemma norm_mul {x : G} (hx : x ∈ D.disk) :
    ‖B.par (n • x)‖ = ‖(n : ℚ_[q])‖ * ‖B.par x‖ := by
  obtain ⟨e,h⟩ := D.in_disk hx
  simpa only [e] using D.scale _ h

lemma no_torsion (hn : n ≠ 0) (x : G) (hx : x ∈ D.disk) (h : n • x = 0) : x = 0 := by
  have he := D.norm_mul hx
  rw [h, B.par_zero, norm_zero, eq_comm, mul_eq_zero] at he
  have hc := norm_eq_zero.mp (he.resolve_left
    (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hn)))
  exact (D.in_disk hx).1.symm.trans (by rw [hc,B.pt_zero])

lemma in_map (hn : n ≠ 0) (x : G) (hx : x ∈ D.disk) :
    x ∈ D.disk.map (nsmulAddMonoidHom n) ↔ ‖B.par x‖ ≤ ‖(n : ℚ_[q])‖ * ‖u‖ := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change ‖B.par (n • y)‖ ≤ _
    rw [D.norm_mul hy]
    exact mul_le_mul_of_nonneg_left (D.in_disk hy).2 (norm_nonneg _)
  · intro h
    obtain ⟨e,hx⟩ := D.in_disk hx
    obtain ⟨t,h1,h2⟩ := D.onto _ hx
    rw [h2] at h
    exact ⟨B.pt t, D.contains (le_of_mul_le_mul_left h
      (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn))), h1.symm.trans e⟩

/-- Rescale the closed ball to the p-adic integers. -/
def scaled (x : D.disk) : ℤ_[q] :=
  ⟨B.par x / u, by
    rw [norm_div, div_le_iff₀ D.nz, one_mul]
    exact (D.in_disk x.property).2⟩

lemma scaled_surjective : Function.Surjective D.scaled := by
  intro y
  have h : ‖(y : ℚ_[q]) * u‖ ≤ ‖u‖ := by
    rw [_root_.norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) y.property
  refine ⟨⟨_,D.contains h⟩,?_⟩
  apply Subtype.ext
  change B.par (B.pt ((y : ℚ_[q]) * u)) / u = _
  rw [D.inverse _ h, mul_div_cancel_right₀ _ (norm_pos_iff.mp D.nz)]

variable {k : ℕ} (hk : ‖(n : ℚ_[q])‖ = ‖(q : ℚ_[q]) ^ k‖)

include hk in
lemma mod_zero (y : ℤ_[q]) : PadicInt.toZModPow k y = 0 ↔ ‖(y : ℚ_[q])‖ ≤ ‖(n : ℚ_[q])‖ := by
  rw [hk, Padic.norm_p_pow, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def]

include hk in
lemma residue_sub (x y : D.disk) :
    PadicInt.toZModPow k (D.scaled (x - y)) =
      PadicInt.toZModPow k (D.scaled x) - PadicInt.toZModPow k (D.scaled y) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, mod_zero hk, PadicInt.coe_sub,
    PadicInt.coe_sub]
  change ‖B.par (x.val - y.val) / u - (B.par x / u - B.par y / u)‖ ≤ _
  rw [← sub_div, ← sub_div, norm_div, div_le_iff₀ D.nz]
  obtain ⟨ex,hx⟩ := D.in_disk x.property
  obtain ⟨ey,hy⟩ := D.in_disk y.property
  simpa only [ex,ey] using D.err _ _ hx hy

/-- The reduction map in coordinate t/u modulo q^k. -/
def reduction (hk : ‖(n : ℚ_[q])‖ = ‖(q : ℚ_[q]) ^ k‖) : D.disk →+ ZMod (q^k) :=
  AddMonoidHom.mk' (fun x => PadicInt.toZModPow k (D.scaled x)) (by
    intro x y
    apply sub_eq_iff_eq_add.mp
    simpa only [add_sub_cancel_right] using (D.residue_sub hk (x + y) y).symm)

include hk in
lemma relative_index (hn : n ≠ 0) :
    (D.disk.map (nsmulAddMonoidHom n)).relIndex D.disk = q ^ k := by
  have he : (D.disk.map (nsmulAddMonoidHom n)).addSubgroupOf D.disk =
      (D.reduction hk).ker := by
    ext x
    change (x.val ∈ D.disk.map (nsmulAddMonoidHom n)) ↔
      PadicInt.toZModPow k (D.scaled x) = 0
    rw [D.in_map hn _ x.property,mod_zero hk]
    change _ ↔ ‖B.par x / u‖ ≤ _
    rw [norm_div, div_le_iff₀ D.nz]
  have sur : Function.Surjective (D.reduction hk) :=
    (ZMod.ringHom_surjective (PadicInt.toZModPow k)).comp D.scaled_surjective
  rw [AddSubgroup.relIndex, he, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr sur, AddSubgroup.card_top, Nat.card_zmod]
end Good

include B

/-- If v_q(n)=k then the order of G/n is q^k times the order of G[n].
Both groups are finite. -/
theorem index_of_norm (n k : ℕ) (hn : n ≠ 0)
    (hk : ‖(n : ℚ_[q])‖ = ‖(q : ℚ_[q]) ^ k‖) :
    Finite (AddSubgroup.torsionBy G (n : ℤ)) ∧
    Finite (G ⧸ (nsmulAddMonoidHom (α := G) n).range) ∧
    Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) n).range) =
      q^k * Nat.card (AddSubgroup.torsionBy G (n : ℤ)) := by
  obtain ⟨u,D⟩ := B.exists_good n hn
  have hmap : D.disk.map (nsmulAddMonoidHom n) ≤ D.disk := by
    rintro _ ⟨x,hx,rfl⟩
    exact D.disk.nsmul_mem hx n
  have heq : (nsmulAddMonoidHom (α := G) n).ker = AddSubgroup.torsionBy G (n : ℤ) := by
    ext x
    exact AddSubgroup.torsionBy.nsmul_iff.symm
  obtain ⟨hf,h⟩ := transfer D.disk _ hmap (D.no_torsion hn)
  rw [heq] at hf
  rw [D.relative_index hk hn,heq,AddSubgroup.index_eq_card] at h
  refine ⟨hf, Nat.finite_of_card_ne_zero ?_, h⟩
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (Fact.out : q.Prime).ne_zero) Nat.card_pos.ne'

/-- Formula for a prime multiplier, including the residue characteristic. -/
theorem prime_index (p : ℕ) (hp : p.Prime) :
    Finite (AddSubgroup.torsionBy G (p : ℤ)) ∧
    Finite (G ⧸ (nsmulAddMonoidHom (α := G) p).range) ∧
    Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) p).range) =
      (if p = q then p else 1) * Nat.card (AddSubgroup.torsionBy G (p : ℤ)) := by
  by_cases h : p = q
  · subst p
    simpa using B.index_of_norm q 1 hp.ne_zero (by rw [pow_one])
  · have hn : ‖(p : ℚ_[q])‖ = ‖(q : ℚ_[q]) ^ (0 : ℕ)‖ := by
      rw [pow_zero,norm_one,Padic.norm_natCast_eq_one_iff]
      exact (Nat.coprime_primes Fact.out hp).mpr (Ne.symm h)
    simpa [h] using B.index_of_norm p 0 hp.ne_zero hn

end Padic
end Chart
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Chart.index_of_norm
#print axioms ECPoints.PadicChart.Chart.prime_index
