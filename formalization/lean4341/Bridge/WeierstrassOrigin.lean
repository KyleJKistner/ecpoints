import OAI.NumberTheory.RankCircuits.XL.Reef.Pt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# A strict local parameter at infinity on a Weierstrass curve

Use t=X/Y, w=Z/Y in projective coordinates. The equation is w L(t,w)=t³
with L(0,0)=1, so the strict inverse function theorem applies over every
complete nontrivially normed field.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
namespace ECPoints.PadicChart
open Filter Topology OAI.NumberTheory.RankCircuits.XL.Reef

section
variable {F : Type*} [NontriviallyNormedField F]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace F V]

/-- A scalar function having a strict derivative at zero. -/
def SD (f : V → F) : Prop := ∃ d : V →L[F] F, HasStrictFDerivAt f d 0

namespace SD
variable {f g : V → F}

lemma continuous (h : SD f) : ContinuousAt f 0 := h.choose_spec.continuousAt

lemma const (a : F) : SD (fun _ : V => a) := ⟨0,hasStrictFDerivAt_const ..⟩
lemma self : SD (fun t : F => t) := ⟨_,hasStrictFDerivAt_id _⟩
lemma fst : SD (fun z : F × F => z.1) := ⟨_, hasStrictFDerivAt_fst⟩
lemma snd : SD (fun z : F × F => z.2) := ⟨_, hasStrictFDerivAt_snd⟩

lemma sub (h : SD f) (k : SD g) : SD (fun t => f t - g t) :=
  ⟨_, h.choose_spec.sub k.choose_spec⟩

lemma add (h : SD f) (k : SD g) : SD (fun t => f t + g t) :=
  ⟨_, h.choose_spec.add k.choose_spec⟩

lemma mul (h : SD f) (k : SD g) : SD (fun t => f t * g t) :=
  ⟨_, h.choose_spec.mul k.choose_spec⟩

lemma neg (h : SD f) : SD (fun t => -f t) := ⟨_,h.choose_spec.neg⟩
lemma pow (h : SD f) (n : ℕ) : SD (fun t => f t ^ n) := ⟨_,h.choose_spec.pow _⟩

lemma inv (h : SD f) (hf : f 0 ≠ 0) : SD (fun t => (f t)⁻¹) :=
  ⟨_,(hasStrictFDerivAt_inv' (𝕜 := F) hf).comp 0 h.choose_spec⟩

lemma div (h : SD f) (k : SD g) (hg : g 0 ≠ 0) : SD (fun t => f t / g t) := by
  simp only [div_eq_mul_inv]
  exact h.mul (k.inv hg)

lemma congr (h : SD f) (he : f =ᶠ[𝓝 0] g) : SD g :=
  ⟨_,h.choose_spec.congr_of_eventuallyEq he⟩

lemma comp {u : F → F} (h : SD u) (k : SD f) (hf : f 0 = 0) : SD (fun t => u (f t)) := by
  obtain ⟨_,d⟩ := h
  rw [← hf] at d
  exact ⟨_,d.comp _ k.choose_spec⟩

lemma first {u : F → F} (h : SD u) : SD (fun z : F × F => u z.1) := h.comp fst rfl
lemma second {u : F → F} (h : SD u) : SD (fun z : F × F => u z.2) := h.comp snd rfl

end SD
end

namespace Origin
variable {F : Type*} [NontriviallyNormedField F] (E : WeierstrassCurve F)

def L (t w : F) : F := 1 + E.a₁*t + E.a₃*w - E.a₂*t^2 - E.a₄*t*w - E.a₆*w^2

@[simp] lemma L_zero : L E 0 0 = 1 := by simp [L]

lemma sd_L {V : Type*} [NormedAddCommGroup V] [NormedSpace F V] {t w : V → F}
    (ht : SD t) (hw : SD w) : SD (fun x => L E (t x) (w x)) := by
  unfold L
  exact (((((SD.const 1).add ((SD.const E.a₁).mul ht)).add
    ((SD.const E.a₃).mul hw)).sub ((SD.const E.a₂).mul (ht.pow 2))).sub
    (((SD.const E.a₄).mul ht).mul hw)).sub ((SD.const E.a₆).mul (hw.pow 2))

def graph (z : F × F) : F × F := (z.1,z.2 * L E z.1 z.2 - z.1^3)

@[simp] lemma graph_zero : graph E 0 = 0 := by simp [graph]

lemma strict_graph : HasStrictFDerivAt (graph E)
    (ContinuousLinearEquiv.refl F (F × F)).toContinuousLinearMap 0 := by
  have d := (sd_L E SD.fst SD.snd).choose_spec
  have ht := hasStrictFDerivAt_fst (𝕜 := F) (p := (0 : F × F))
  have hw := hasStrictFDerivAt_snd (𝕜 := F) (p := (0 : F × F))
  have hd := ht.prodMk ((hw.mul d).sub (ht.pow 3))
  convert hd using 1
  · rfl
  · ext <;> simp

section Complete
variable [CompleteSpace F]

def inverse : F × F → F × F :=
  (strict_graph E).localInverse _ (ContinuousLinearEquiv.refl F _) 0

def w (t : F) := (inverse E (t,0)).2

@[simp] lemma w_zero : w E 0 = 0 := by
  have hi := (strict_graph E).localInverse_apply_image
  rw [graph_zero] at hi
  exact congrArg Prod.snd hi

lemma sd_w : SD (w E) := by
  have hi := (strict_graph E).to_localInverse
  rw [graph_zero] at hi
  have hj := (hasStrictFDerivAt_id (𝕜 := F) (0 : F)).prodMk
    (hasStrictFDerivAt_const (𝕜 := F) (0 : F) (0 : F))
  exact ⟨_,(hi.comp (f := fun t : F => (t,(0 : F))) 0 hj).snd⟩

lemma equation : ∀ᶠ t in 𝓝 (0 : F), w E t * L E t (w E t) = t^3 := by
  have hi := (strict_graph E).eventually_right_inverse
  rw [graph_zero] at hi
  have hj : Tendsto (fun t : F => (t, (0 : F))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hj.eventually hi] with t ht
  change graph E (inverse E (t,0)) = (t,0) at ht
  have h : (inverse E (t,0)).1 = t := congrArg Prod.fst ht
  have k := congrArg Prod.snd ht
  simp only [graph, h, sub_eq_zero] at k
  exact k

lemma unique :
    ∀ᶠ z in 𝓝 (0 : F × F), z.2 * L E z.1 z.2 = z.1^3 → w E z.1 = z.2 := by
  filter_upwards [(strict_graph E).eventually_left_inverse] with z hz
  intro h
  change inverse E (graph E z) = z at hz
  rw [show graph E z = (z.1,0) by simp [graph,h]] at hz
  exact congrArg Prod.snd hz
end Complete

variable {E}

def patch (P : Pt E) : Prop := P = 0 ∨ P.y ≠ 0
def par (P : Pt E) : F := P.x / P.y
def ht (P : Pt E) : F := P.y⁻¹

@[simp] lemma par_zero : par (0 : Pt E) = 0 := by simp [par]
@[simp] lemma ht_zero : ht (0 : Pt E) = 0 := by simp [ht]
@[simp] lemma patch_zero : patch (0 : Pt E) := Or.inl rfl

lemma ne_of_y {P : Pt E} (hy : P.y ≠ 0) : P ≠ 0 := by
  rintro rfl
  exact hy Pt.y_zero

lemma coord_eq {P Q : Pt E} (hp : patch P) (hq : patch Q)
    (hv : par P = par Q) (hw : ht P = ht Q) : P = Q := by
  have hy : P.y = Q.y := inv_injective hw
  rcases hp with rfl|hp
  · exact (hq.resolve_right (not_not.mpr hy.symm)).symm
  rcases hq with rfl|hq
  · exact (hp hy).elim
  refine Pt.eq_of_xy (ne_of_y hp) (ne_of_y hq) ?_ hy
  unfold par at hv
  rw [hy] at hv
  exact (div_left_inj' hq).mp hv

lemma equation_of_patch {P : Pt E} (h : patch P) :
    ht P * L E (par P) (ht P) = (par P)^3 := by
  rcases h with rfl|hy
  · simp
  unfold ht L par
  field_simp
  linear_combination Pt.eqn (ne_of_y hy)

lemma of_equation [E.IsElliptic] {t u : F} (h : u * L E t u = t^3) :
    ∃ P : Pt E, patch P ∧ par P = t ∧ ht P = u := by
  by_cases hu : u = 0
  · subst u
    have he : t = 0 := by simpa using h.symm
    exact ⟨0,patch_zero,par_zero.trans he.symm, ht_zero⟩
  have hp : (u⁻¹)^2 + E.a₁*(t/u)*u⁻¹ + E.a₃*u⁻¹ =
      (t/u)^3 + E.a₂*(t/u)^2 + E.a₄*(t/u) + E.a₆ := by
    field_simp
    unfold L at h
    linear_combination h
  refine ⟨Pt.mk E _ _ hp,.inr (inv_ne_zero hu), ?_, inv_inv u⟩
  change (t/u) / u⁻¹ = t
  field_simp

section Complete
variable [CompleteSpace F] (E) [E.IsElliptic]

open scoped Classical in
def point (t : F) : Pt E :=
  if h : w E t * L E t (w E t) = t^3 then
    (of_equation h).choose
  else 0

lemma spec (t : F) (h : w E t * L E t (w E t) = t^3) :
    patch (point E t) ∧ par (point E t) = t ∧ ht (point E t) = w E t := by
  rw [point,dite_eq_left h]
  exact (of_equation h).choose_spec

@[simp] lemma point_zero : point E 0 = 0 := by
  obtain ⟨hp,h1,h2⟩ := spec E 0 (by simp)
  exact coord_eq hp patch_zero (by simpa using h1) (by simpa using h2)

lemma left : ∀ᶠ t in 𝓝 (0 : F), par (point E t) = t :=
  (equation E).mono fun t h => (spec E t h).2.1

lemma recover :
    ∀ᶠ z in 𝓝 (0 : F × F), ∀ P : Pt E, patch P → par P = z.1 → ht P = z.2 →
      point E (par P) = P := by
  filter_upwards [unique E] with z hz
  intro P hp h1 h2
  have h := equation_of_patch hp
  have e : w E (par P) = ht P := by
    rw [h1,h2] at h ⊢
    exact hz h
  obtain ⟨h0,t,s⟩ := spec E (par P) (by rw [e]; exact h)
  exact coord_eq h0 hp t (s.trans e)

lemma recover_limit {α : Type*} {𝓕 : Filter α} {P : α → Pt E}
    (h0 : ∀ᶠ a in 𝓕, patch (P a))
    (h1 : Tendsto (fun a => par (P a)) 𝓕 (𝓝 0))
    (h2 : Tendsto (fun a => ht (P a)) 𝓕 (𝓝 0)) :
    ∀ᶠ a in 𝓕, point E (par (P a)) = P a := by
  filter_upwards [h0,(h1.prodMk_nhds h2).eventually (recover E)] with a ha hb
  exact hb _ ha rfl rfl

/-- There is an affine point off the vertical tangent locus. -/
lemma exists_regular [CharZero F] : ∃ R : Pt E, R ≠ 0 ∧ R.dy ≠ 0 := by
  have hc : ContinuousAt (fun t => 2 + E.a₁*t + E.a₃*w E t) (0 : F) :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
      (continuousAt_const.mul (sd_w E).continuous)
  have h : ∀ᶠ t in 𝓝 (0 : F), 2 + E.a₁*t + E.a₃*w E t ≠ 0 :=
    hc.eventually_ne (by simp)
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp ((equation E).and h)
  obtain ⟨t,ht,htr⟩ := NormedField.exists_norm_lt F hr
  obtain ⟨e,d⟩ := he t (by simpa [Metric.mem_ball] using htr)
  obtain ⟨hp,h1,h2⟩ := spec E _ e
  have hn : point E t ≠ 0 := fun h => (norm_pos_iff.mp ht) (by rw [← h1,h,par_zero])
  have hy := hp.resolve_left hn
  refine ⟨point E t,hn,fun he => d ?_⟩
  have z : 2 + E.a₁*par (point E t) + E.a₃*Origin.ht (point E t) =
      (point E t).dy / (point E t).y := by
    unfold Pt.dy par Origin.ht
    field_simp
  rw [h1,h2,he,zero_div] at z
  exact z

end Complete
end Origin
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Origin.exists_regular
#print axioms ECPoints.PadicChart.Origin.recover_limit
