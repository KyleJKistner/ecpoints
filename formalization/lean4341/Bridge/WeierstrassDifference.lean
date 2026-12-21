import Bridge.WeierstrassOrigin

/-!
# The local subtraction law at infinity

Use an auxiliary affine point R. First show that the affine coordinates of
R+P(t) are regular near t=0 by cancelling poles in the chord formula.
Then subtract R+P(s) from R+P(t) using the reciprocal slope. This avoids
having to differentiate a chord slope across the diagonal.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
namespace ECPoints.PadicChart
open Filter Topology OAI.NumberTheory.RankCircuits.XL.Reef

namespace Origin
variable {F : Type*} [NontriviallyNormedField F] {E : WeierstrassCurve F}

/-- Cancel the apparent poles in the formulas for R + P(t). -/
lemma shift_formula {R P : Pt E} (hR : R ≠ 0) (hP : P ≠ 0) {t A B : F}
    (ht : t ≠ 0) (ha : A ≠ 0) (hA : t^2 * (R.x - P.x) = A)
    (hB : t^3 * (R.y - P.y) = B) :
    R + P ≠ 0 ∧
    (R + P).x = R.x - t^2/A * R.dx + t*B/A^2 * R.dy ∧
    (R + P).y = t*B/A^2 * R.dx - B^2/A^3 * R.dy - R.y - E.a₁*(R+P).x - E.a₃ := by
  have hne : R + P ≠ 0 := by
    intro hz
    exact ha (by rw [← hA, ((Pt.add_eq_zero_iff hR hP).mp hz).1,sub_self,mul_zero])
  obtain ⟨m,h⟩ := Pt.exists_chord hR hP hne
  have hm : m * t * A = B := by
    rw [← hA,← hB]
    linear_combination t^3 * h.through
  have h0 : t^2/A * (R.x - P.x) = 1 := by
    rw [div_mul_eq_mul_div, hA, div_self ha]
  have h1 : t*B/A^2 = t^2/A * m := by rw [← hm]; field_simp
  have h2 : B^2/A^3 = t^2/A * m^2 := by rw [← hm]; field_simp
  have hx : (R+P).x = R.x - t^2/A * R.dx + t*B/A^2 * R.dy := by
    rw [h1]
    linear_combination -(t^2/A) * h.derivative + (R.x - (R+P).x) * h0
  refine ⟨hne,hx,?_⟩
  rw [h.y_add,hx,h1,h2]
  ring

section Shift
variable [CompleteSpace F] [E.IsElliptic]

lemma shift {R : Pt E} (hR : R ≠ 0) :
    (∀ᶠ t in 𝓝 (0 : F), R + point E t ≠ 0) ∧
    SD (fun t => (R + point E t).x) ∧ SD (fun t => (R + point E t).y) := by
  let A := fun t => R.x*t^2 - L E t (w E t)
  let B := fun t => R.y*t^3 - L E t (w E t)
  have a : SD A := ((SD.const R.x).mul (SD.self.pow 2)).sub (sd_L E SD.self (sd_w E))
  have b : SD B := ((SD.const R.y).mul (SD.self.pow 3)).sub (sd_L E SD.self (sd_w E))
  have a0 : A 0 ≠ 0 := by simp [A]
  have f : ∀ᶠ t in 𝓝 (0 : F), R + point E t ≠ 0 ∧
      (R + point E t).x = R.x - t^2/A t * R.dx + t*B t/(A t)^2 * R.dy ∧
      (R + point E t).y = t*B t/(A t)^2 * R.dx - (B t)^2/(A t)^3 * R.dy -
         R.y - E.a₁*(R + point E t).x - E.a₃ := by
    filter_upwards [equation E,a.continuous.eventually_ne a0] with t he ha
    by_cases h : t = 0
    · subst t
      simp [hR, A, B, Pt.dy]
      ring
    obtain ⟨hp,h1,h2⟩ := spec E t he
    have hn : point E t ≠ 0 := fun e => h (by rw [← h1,e,par_zero])
    have hy := hp.resolve_left hn
    have e : L E t (w E t) = t^3 * (point E t).y := by
      rw [← he,← h2,Origin.ht]
      field_simp
    have et : (point E t).x = t * (point E t).y := (div_eq_iff hy).mp h1
    apply shift_formula hR hn h ha
    · unfold A
      rw [e,et]
      ring
    · unfold B
      rw [e]
      ring
  have d := (SD.self.pow 2).div a a0
  have m := (SD.self.mul b).div (a.pow 2) (pow_ne_zero _ a0)
  have n := (b.pow 2).div (a.pow 3) (pow_ne_zero _ a0)
  have x : SD (fun t => (R + point E t).x) :=
    (((SD.const R.x).sub (d.mul (SD.const R.dx))).add
      (m.mul (SD.const R.dy))).congr (f.mono fun _ h => h.2.1.symm)
  exact ⟨f.mono fun _ h => h.1, x,
    (((((m.mul (SD.const R.dx)).sub (n.mul (SD.const R.dy))).sub
      (SD.const R.y)).sub ((SD.const E.a₁).mul x)).sub
      (SD.const E.a₃)).congr (f.mono fun _ h => h.2.2.symm)⟩

end Shift

/-- Reciprocal slope for the chord from P to -Q, including the vertical case. -/
structure Reciprocal (P Q : Pt E) (r : F) : Prop where
  same : P = Q → r = 0
  inv : ∀ m, Pt.Chord P (-Q) m → r*m = 1

variable {P Q : Pt E}

def delta (P Q : Pt E) := P.y + Q.y + E.a₁*Q.x + E.a₃
def den (P Q : Pt E) :=
  P.x^2 + P.x*Q.x + Q.x^2 + E.a₂*(P.x + Q.x) + E.a₄ - E.a₁*(-Q.y - E.a₁*Q.x - E.a₃)
def r₁ (P Q : Pt E) := (P.x - Q.x) / delta P Q
def r₂ (P Q : Pt E) := (P.y - Q.y + E.a₁*(P.x - Q.x)) / den P Q

lemma reciprocal₁ (hQ : Q ≠ 0) (hd : delta P Q ≠ 0) : Reciprocal P Q (r₁ P Q) := by
  refine ⟨by intro e; simp [r₁,e],?_⟩
  intro m h
  rw [r₁,div_mul_eq_mul_div,mul_comm _ m,← Pt.x_neg Q,h.through,Pt.y_neg hQ]
  exact (div_eq_iff hd).mpr (by unfold delta; ring)

lemma reciprocal₂ (hQ : Q ≠ 0) (hd : den P Q ≠ 0) : Reciprocal P Q (r₂ P Q) := by
  refine ⟨by intro e; simp [r₂,e],?_⟩
  intro m h
  rw [r₂,div_mul_eq_mul_div,mul_comm _ m]
  apply (div_eq_iff hd).mpr
  have he := h.cross
  rw [Pt.x_neg,Pt.y_neg hQ] at he
  unfold den
  linear_combination he

def X (P Q : Pt E) (r : F) : F := 1 + E.a₁*r - (E.a₂ + P.x + Q.x)*r^2
def Y (P Q : Pt E) (r : F) : F :=
  -(X P Q r - P.x*r^2) - P.y*r^3 - E.a₁*X P Q r*r - E.a₃*r^3

@[simp] lemma X_zero (P Q : Pt E) : X P Q 0 = 1 := by simp [X]
@[simp] lemma Y_zero (P Q : Pt E) : Y P Q 0 = -1 := by simp [Y]

lemma difference_formula (hP : P ≠ 0) (hQ : Q ≠ 0) {r : F}
    (hr : Reciprocal P Q r) (hY : Y P Q r ≠ 0) :
    patch (P - Q) ∧ par (P - Q) = r * X P Q r / Y P Q r ∧ ht (P - Q) = r^3 / Y P Q r := by
  by_cases e : P = Q
  · simp [hr.same e,e]
  obtain ⟨m,h⟩ := Pt.exists_chord hP (neg_ne_zero.mpr hQ)
    (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr e)
  have hm := hr.inv _ h
  have hr' : r ≠ 0 := left_ne_zero_of_mul (hm.symm ▸ one_ne_zero)
  have hx : X P Q r = (P-Q).x * r^2 := by
    rw [sub_eq_add_neg,h.x_add,Pt.x_neg]
    unfold X
    linear_combination -(r*m+1+E.a₁*r) * hm
  have hy : Y P Q r = (P-Q).y * r^3 := by
    rw [Y,hx,sub_eq_add_neg P Q,h.y_add]
    linear_combination ((P+ -Q).x - P.x) * r^2 * hm
  have hn : (P-Q).y ≠ 0 := by
    rw [hy] at hY
    exact left_ne_zero_of_mul hY
  refine ⟨Or.inr hn,?_,?_⟩
  · rw [hx,hy,par]
    field_simp
  · rw [hy,ht]
    field_simp

section Smooth
variable [CompleteSpace F] [E.IsElliptic]

lemma difference_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace F V]
    {P Q : V → Pt E} (hP : ∀ᶠ z in 𝓝 0, P z ≠ 0) (hQ : ∀ᶠ z in 𝓝 0, Q z ≠ 0)
    (h : P 0 = Q 0) (hdy : (P 0).dy ≠ 0)
    (px : SD (fun z => (P z).x)) (py : SD (fun z => (P z).y))
    (qx : SD (fun z => (Q z).x)) (qy : SD (fun z => (Q z).y)) :
    SD (fun z => par (P z - Q z)) ∧
    ∀ᶠ z in 𝓝 0, point E (par (P z - Q z)) = P z - Q z := by
  have d : SD (fun z => delta (P z) (Q z)) :=
    ((py.add qy).add ((SD.const E.a₁).mul qx)).add (SD.const E.a₃)
  have d0 : delta (P 0) (Q 0) ≠ 0 := by
    unfold delta
    rw [← h, ← two_mul]
    exact hdy
  let r := fun z => r₁ (P z) (Q z)
  have hr : SD r := (px.sub qx).div d d0
  have r0 : r 0 = 0 := by simp [r,r₁,h]
  have hx : SD (fun z => X (P z) (Q z) (r z)) :=
    ((SD.const 1).add ((SD.const E.a₁).mul hr)).sub
      ((((SD.const E.a₂).add px).add qx).mul (hr.pow 2))
  have hy : SD (fun z => Y (P z) (Q z) (r z)) :=
    ((((hx.sub (px.mul (hr.pow 2))).neg.sub (py.mul (hr.pow 3))).sub
      (((SD.const E.a₁).mul hx).mul hr))).sub ((SD.const E.a₃).mul (hr.pow 3))
  have hy0 : Y (P 0) (Q 0) (r 0) ≠ 0 := by simp [r0]
  have hf : ∀ᶠ z in 𝓝 0, patch (P z - Q z) ∧
      par (P z - Q z) = r z * X (P z) (Q z) (r z) / Y (P z) (Q z) (r z) ∧
      ht (P z - Q z) = (r z)^3 / Y (P z) (Q z) (r z) := by
    filter_upwards [hP,hQ,d.continuous.eventually_ne d0,hy.continuous.eventually_ne hy0]
      with z hp hq hd hk
    exact difference_formula hp hq (reciprocal₁ hq hd) hk
  have hp : SD (fun z => par (P z - Q z)) :=
    ((hr.mul hx).div hy hy0).congr (hf.mono fun _ e => e.2.1.symm)
  have hw : SD (fun z => ht (P z - Q z)) :=
    ((hr.pow 3).div hy hy0).congr (hf.mono fun _ e => e.2.2.symm)
  refine ⟨hp, recover_limit E (hf.mono fun _ e => e.1) ?_ ?_⟩
  · simpa only [h,sub_self,par_zero] using hp.continuous.tendsto
  · simpa only [h,sub_self,ht_zero] using hw.continuous.tendsto

variable (E) [CharZero F]

lemma subtraction :
    SD (fun z : F × F => par (point E z.1 - point E z.2)) ∧
    ∀ᶠ z in 𝓝 (0 : F × F),
      point E (par (point E z.1 - point E z.2)) = point E z.1 - point E z.2 := by
  obtain ⟨R,hR,hdy⟩ := exists_regular E
  obtain ⟨h,px,py⟩ := shift hR
  have h₁ := (continuous_fst.tendsto (0 : F × F)).eventually h
  have h₂ := (continuous_snd.tendsto (0 : F × F)).eventually h
  have k := difference_smooth
    (P := fun z : F × F => R + point E z.1) (Q := fun z => R + point E z.2)
    h₁ h₂ rfl (by simpa using hdy) px.first py.first px.second py.second
  simpa only [add_sub_add_left_eq_sub] using k

end Smooth

/-- Differentiating along the first axis and the diagonal suffices. -/
lemma strict_of_axis {f : F × F → F} (h : SD f)
    (h₁ : ∀ᶠ t in 𝓝 0, f (t,0) = t)
    (h₂ : ∀ᶠ t in 𝓝 0, f (t,t) = 0) :
    HasStrictFDerivAt f (ContinuousLinearMap.fst F F F - ContinuousLinearMap.snd F F F) 0 := by
  obtain ⟨d,hd⟩ := h
  have i := hasStrictFDerivAt_id (𝕜 := F) (0 : F)
  have c := hasStrictFDerivAt_const (𝕜 := F) (0 : F) (0 : F)
  have e₁ := (hd.comp (f := fun t : F => (t,(0 : F))) 0 (i.prodMk c)).hasFDerivAt
  have e₂ := (hd.comp (f := fun t : F => (t,t)) 0 (i.prodMk i)).hasFDerivAt
  have k₁ := e₁.unique (i.hasFDerivAt.congr_of_eventuallyEq h₁)
  have k₂ := e₂.unique (c.hasFDerivAt.congr_of_eventuallyEq h₂)
  have e : d = ContinuousLinearMap.fst F F F - ContinuousLinearMap.snd F F F := by
    apply ContinuousLinearMap.ext
    intro z
    have a : d (z.1-z.2, 0) = z.1-z.2 := DFunLike.congr_fun k₁ (z.1-z.2)
    have b : d (z.2,z.2) = 0 := DFunLike.congr_fun k₂ z.2
    calc
      d z = d ((z.1-z.2,0)+(z.2,z.2)) := by simp
      _ = z.1-z.2 := by rw [map_add,a,b,add_zero]
  rw [← e]
  exact hd

lemma strict_subtraction (E : WeierstrassCurve F) [CompleteSpace F] [CharZero F] [E.IsElliptic] :
    HasStrictFDerivAt (fun z : F × F => par (point E z.1 - point E z.2))
      (ContinuousLinearMap.fst F F F - ContinuousLinearMap.snd F F F) 0 := by
  apply strict_of_axis (subtraction E).1
  · simpa only [point_zero,sub_zero] using left E
  · simp

end Origin
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Origin.strict_subtraction
#print axioms ECPoints.PadicChart.Origin.subtraction
