import Bridge.WeierstrassDifference
import Mathlib.GroupTheory.Index

/-!
# Finite index of subgroups containing a parameter neighbourhood

Over a proper normed field, normalize homogeneous coordinates to norm one
and extract a convergent subsequence. At an affine limit use either of two
reciprocal chord formulas. Nonsingularity guarantees that at least one
works, including at a point of order two.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
namespace ECPoints.PadicChart
open Filter Topology OAI.NumberTheory.RankCircuits.XL.Reef

namespace Origin
variable {F : Type*} [NontriviallyNormedField F] {E : WeierstrassCurve F}
variable {I : Type*} {l : Filter I} {P : I → Pt E} {R : Pt E}

lemma reciprocal_limit (hr : R ≠ 0)
    (hx : Tendsto (fun i => (P i).x) l (𝓝 R.x))
    (hy : Tendsto (fun i => (P i).y) l (𝓝 R.y)) :
    ∃ r : I → F, Tendsto r l (𝓝 0) ∧ ∀ᶠ i in l, Reciprocal (P i) R (r i) := by
  by_cases hd : R.dy ≠ 0
  · have d : Tendsto (fun i => delta (P i) R) l (𝓝 (delta R R)) :=
      ((hy.add_const _).add_const _).add_const _
    have dne : delta R R ≠ 0 := by rw [delta,← two_mul]; exact hd
    refine ⟨fun i => r₁ (P i) R, ?_, (d.eventually_ne dne).mono fun _ h => reciprocal₁ hr h⟩
    have k := (hx.sub_const R.x).div d dne
    rw [sub_self,zero_div] at k
    exact k
  · have hdy := not_ne_iff.mp hd
    have e : den R R = R.dx := by
      unfold den Pt.dx
      unfold Pt.dy at hdy
      linear_combination E.a₁*hdy
    have dne : den R R ≠ 0 := by rw [e]; exact (Pt.gradient hr).resolve_right hd
    have d : Tendsto (fun i => den (P i) R) l (𝓝 (den R R)) :=
      (((((hx.pow 2).add (hx.mul_const _)).add_const _).add
        ((hx.add_const R.x).const_mul E.a₂)).add_const _).sub_const _
    refine ⟨fun i => r₂ (P i) R, ?_, (d.eventually_ne dne).mono fun _ h => reciprocal₂ hr h⟩
    have k := ((hy.sub_const R.y).add ((hx.sub_const R.x).const_mul E.a₁)).div d dne
    rw [sub_self,sub_self,mul_zero,zero_add,zero_div] at k
    exact k

lemma affine_limit (hr : R ≠ 0) (hp : ∀ᶠ i in l, P i ≠ 0)
    (hx : Tendsto (fun i => (P i).x) l (𝓝 R.x))
    (hy : Tendsto (fun i => (P i).y) l (𝓝 R.y)) :
    (∀ᶠ i in l, patch (P i - R)) ∧
    Tendsto (fun i => par (P i - R)) l (𝓝 0) ∧
    Tendsto (fun i => ht (P i - R)) l (𝓝 0) := by
  obtain ⟨r,r0,recip⟩ := reciprocal_limit hr hx hy
  have x : Tendsto (fun i => X (P i) R (r i)) l (𝓝 (X R R 0)) :=
    ((r0.const_mul E.a₁).const_add 1).sub (((hx.const_add E.a₂).add_const R.x).mul (r0.pow 2))
  have y : Tendsto (fun i => Y (P i) R (r i)) l (𝓝 (Y R R 0)) :=
    ((((x.sub (hx.mul (r0.pow 2))).neg.sub (hy.mul (r0.pow 3))).sub
      ((x.const_mul E.a₁).mul r0))).sub ((r0.pow 3).const_mul E.a₃)
  have y0 : Y R R 0 ≠ 0 := by simp
  have h := (hp.and (recip.and (y.eventually_ne y0))).mono
    (fun _ e => difference_formula e.1 hr e.2.1 e.2.2)
  have t := (r0.mul x).div y y0
  have w := (r0.pow 3).div y y0
  simp only [zero_mul,zero_div,zero_pow (by decide : 3 ≠ 0)] at t w
  exact ⟨h.mono fun _ e => e.1, t.congr' (h.mono fun _ e => e.2.1.symm),
    w.congr' (h.mono fun _ e => e.2.2.symm)⟩

/-- Homogeneous equation, with coordinates ordered X,Y,Z. -/
def cubic (E : WeierstrassCurve F) (v : F × F × F) : F :=
  let x := v.1
  let y := v.2.1
  let z := v.2.2
  (y^2*z + E.a₁*x*y*z + E.a₃*y*z^2) -
    (x^3 + E.a₂*x^2*z + E.a₄*x*z^2 + E.a₆*z^3)

lemma cubic_continuous (E : WeierstrassCurve F) : Continuous (cubic E) := by
  unfold cubic
  fun_prop

def Rep (Q : Pt E) (v : F × F × F) : Prop :=
  (Q = 0 ∧ v = (0,1,0)) ∨
    (Q ≠ 0 ∧ v.2.2 ≠ 0 ∧ v.1 = Q.x*v.2.2 ∧ v.2.1 = Q.y*v.2.2)

lemma norm_repr (Q : Pt E) : ∃ v : F × F × F, ‖v‖ = 1 ∧ Rep Q v := by
  by_cases h : Q = 0
  · exact ⟨(0,1,0), by simp [Prod.norm_def], Or.inl ⟨h,rfl⟩⟩
  let a : F × F × F := (Q.x,Q.y,1)
  have ne : a ≠ 0 := by simp [a,Prod.ext_iff]
  have hv : ∃ x : F, ‖x‖ = ‖a‖ := by
    simp only [a,Prod.norm_def]
    rcases max_choice ‖Q.x‖ (max ‖Q.y‖ ‖(1:F)‖) with e|e
    · exact ⟨Q.x,e.symm⟩
    rcases max_choice ‖Q.y‖ ‖(1:F)‖ with f|f
    · exact ⟨Q.y,(e.trans f).symm⟩
    · exact ⟨1,(e.trans f).symm⟩
  obtain ⟨x,hx⟩ := hv
  have nx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact norm_ne_zero_iff.mpr ne)
  refine ⟨x⁻¹ • a, ?_, Or.inr ⟨h, ?_⟩⟩
  · rw [norm_smul,norm_inv,hx,inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  · simp [a,nx,mul_comm]

namespace Rep
variable {Q : Pt E} {v : F × F × F}

lemma cubic_eq (h : Rep Q v) : cubic E v = 0 := by
  rcases h with ⟨rfl,rfl⟩|⟨hq,_,hx,hy⟩
  · simp [cubic]
  simp only [cubic,hx,hy]
  linear_combination v.2.2^3 * Pt.eqn hq

lemma y_patch (h : Rep Q v) (hy : v.2.1 ≠ 0) :
    patch Q ∧ par Q = v.1/v.2.1 ∧ ht Q = v.2.2/v.2.1 := by
  rcases h with ⟨rfl,rfl⟩|⟨_,hz,h1,h2⟩
  · simp
  rw [h2] at hy
  have hn : Q.y ≠ 0 := left_ne_zero_of_mul hy
  refine ⟨Or.inr hn,?_,?_⟩
  · rw [par,h1,h2]
    field_simp
  · rw [ht,h2]
    field_simp

lemma z_patch (h : Rep Q v) (hz : v.2.2 ≠ 0) :
    Q ≠ 0 ∧ Q.x = v.1/v.2.2 ∧ Q.y = v.2.1/v.2.2 := by
  rcases h with ⟨_,rfl⟩|⟨hq,_,h1,h2⟩
  · exact (hz rfl).elim
  refine ⟨hq,?_,?_⟩
  · rw [h1,mul_div_cancel_right₀ _ hz]
  · rw [h2,mul_div_cancel_right₀ _ hz]
end Rep

lemma finite_from_cubic [E.IsElliptic] {v : F × F × F} (hv : cubic E v = 0)
    (hz : v.2.2 ≠ 0) : ∃ R : Pt E, R ≠ 0 ∧ R.x = v.1/v.2.2 ∧ R.y = v.2.1/v.2.2 := by
  have h : (v.2.1/v.2.2)^2 + E.a₁*(v.1/v.2.2)*(v.2.1/v.2.2) + E.a₃*(v.2.1/v.2.2) =
      (v.1/v.2.2)^3 + E.a₂*(v.1/v.2.2)^2 + E.a₄*(v.1/v.2.2) + E.a₆ := by
    field_simp
    unfold cubic at hv
    linear_combination hv
  exact ⟨Pt.mk E _ _ h,Pt.mk_ne E _ _ h,rfl,rfl⟩

lemma projective_limit [l.NeBot] [E.IsElliptic]
    {v : I → F × F × F} {u : F × F × F}
    (h : ∀ i, Rep (P i) (v i)) (hv : Tendsto v l (𝓝 u)) (hu : ‖u‖ = 1) :
    ∃ R : Pt E, (∀ᶠ i in l, patch (P i - R)) ∧
      Tendsto (fun i => par (P i - R)) l (𝓝 0) ∧
      Tendsto (fun i => ht (P i - R)) l (𝓝 0) := by
  have he : cubic E u = 0 :=
    tendsto_nhds_unique (((cubic_continuous E).tendsto _).comp hv)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (h i).cubic_eq.symm))
  by_cases hz : u.2.2 = 0
  · have hx : u.1 = 0 := by simpa [cubic,hz] using he
    have hy : u.2.1 ≠ 0 := by
      intro e
      simp [Prod.norm_def,hx,hz,e] at hu
    have hk := (hv.snd_nhds.fst_nhds.eventually_ne hy).mono fun i hn => (h i).y_patch hn
    have t := hv.fst_nhds.div hv.snd_nhds.fst_nhds hy
    have w := hv.snd_nhds.snd_nhds.div hv.snd_nhds.fst_nhds hy
    rw [hx,zero_div] at t
    rw [hz,zero_div] at w
    refine ⟨0, ?_⟩
    simp only [sub_zero]
    exact ⟨hk.mono fun _ e => e.1, t.congr' (hk.mono fun _ e => e.2.1.symm),
      w.congr' (hk.mono fun _ e => e.2.2.symm)⟩
  · obtain ⟨R,hr,hx,hy⟩ := finite_from_cubic he hz
    have hk := (hv.snd_nhds.snd_nhds.eventually_ne hz).mono fun i hn => (h i).z_patch hn
    refine ⟨R,affine_limit hr (hk.mono fun _ e => e.1) ?_ ?_⟩
    · rw [hx]
      exact (hv.fst_nhds.div hv.snd_nhds.snd_nhds hz).congr' (hk.mono fun _ e => e.2.1.symm)
    · rw [hy]
      exact (hv.snd_nhds.fst_nhds.div hv.snd_nhds.snd_nhds hz).congr' (hk.mono fun _ e => e.2.2.symm)

/-- A normalized subsequence witnesses eventual membership in a single
coset of any subgroup containing a full coordinate neighbourhood. -/
lemma finiteIndex [ProperSpace F] [E.IsElliptic]
    (U : AddSubgroup (Pt E)) (hU : ∀ᶠ t in 𝓝 (0 : F), point E t ∈ U) :
    U.FiniteIndex := by
  suffices h : Finite (Pt E ⧸ U) from AddSubgroup.finiteIndex_of_finite_quotient
  by_contra hn
  let : Infinite (Pt E ⧸ U) := not_finite_iff_infinite.mp hn
  let e := Infinite.natEmbedding (Pt E ⧸ U)
  choose P hP using fun i => QuotientAddGroup.mk_surjective (e i)
  choose v hv hr using fun i => norm_repr (P i)
  have hs : ∀ i, v i ∈ Metric.sphere 0 1 := by simpa [Metric.mem_sphere] using hv
  obtain ⟨u,hu,φ,hφ,hlim⟩ := (isCompact_sphere _ _).tendsto_subseq hs
  rw [Metric.mem_sphere,dist_zero_right] at hu
  obtain ⟨R,hp,ht,hw⟩ := projective_limit (P := P ∘ φ) (fun i => hr (φ i)) hlim hu
  have he : ∀ᶠ i in atTop, e (φ i) = QuotientAddGroup.mk R := by
    filter_upwards [recover_limit E hp ht hw, ht.eventually hU] with i h k
    rw [h] at k
    rw [← hP,QuotientAddGroup.eq_iff_sub_mem]
    exact k
  obtain ⟨i,hi⟩ := he.exists
  obtain ⟨j,hj,hij⟩ := (he.and (eventually_gt_atTop i)).exists
  exact hij.ne (hφ.injective (e.injective (hi.trans hj.symm)))

end Origin
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Origin.finiteIndex
