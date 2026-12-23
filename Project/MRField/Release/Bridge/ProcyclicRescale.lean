import MRField.Release.Bridge.ProcyclicIntegral

/-!
# Bringing a cyclic antiderivative back to Tate coefficients

The consecutive ratios are p-th roots of unity. The p-th power is
therefore independent of the index, hence an ordinary multiplicative
cocycle. Hilbert 90 allows rescaling all entries by one constant so
that the adjusted ratios themselves lie in the Tate line.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ECPoints.Global.Procyclic.Relative
open OAI.NumberTheory.Transcendence Arith Arith.CentralLift
open Function Filter Selmer Selmer.Bar Selmer.Primitive
open scoped Topology

variable {K : IntermediateField ℚ ℂ} {p : ℕ} [NeZero p]
  {y : GK K →* Multiplicative (ZMod p)}

omit [NeZero p] in
theorem ratio_mul (d : ZMod p → qbarˣ) (g h : GK K) (i : ZMod p) :
    ratio y d (g*h) i = spinK K g (ratio y d h i) * ratio y d g (i + index y h) := by
  simp only [ratio,index_mul,map_div,map_mul,MulAut.mul_apply,div_mul_div_cancel]
  rw [add_comm (index y g),add_assoc]

omit [NeZero p] in
theorem ratio_lc (hy : LC₁ (𝓝) y) (d : ZMod p → qbarˣ) (i : ZMod p) :
    IsLocallyConstant (fun g => ratio y d g i) :=
  (spinK_lc (d i)).comp₂
    (((IsLocallyConstant.iff_eventually_eq _).mpr hy).comp (fun j => d (i+j.toAdd))) (· / ·)

/-- The ordinary p-th power cocycle gives a single rescaling, independent
of the index and group element. -/
theorem rescale (hy : LC₁ (𝓝) y) (d : ZMod p → qbarˣ)
    (h : ∀ g i, (ratio y d g (i+1) / ratio y d g i)^p = 1) :
    ∃ e : ZMod p → qbarˣ, (∀ g i, (ratio y e g i)^p = 1) ∧
      ∀ g i, ratio y e g (i+1) / ratio y e g i = ratio y d g (i+1) / ratio y d g i := by
  let f (g : GK K) := (ratio y d g 0)^p
  have independent (g : GK K) (i : ZMod p) : (ratio y d g i)^p = f g := by
    refine cyclic_induction (P := fun j => (ratio y d g j)^p = f g) rfl ?_ i
    intro j hj
    rw [← hj,← div_eq_one,← div_pow,h]
  have mul (g h : GK K) : f (g*h) = spin g.val (f h) * f g := by
    change (ratio y d (g*h) 0)^p = _
    rw [ratio_mul,mul_pow,← map_pow,independent,independent]
    rfl
  obtain ⟨u,hu⟩ := hilbert (GK K).subtype continuous_subtype_val Subtype.val_injective f
    ((ratio_lc hy d 0).comp (fun a => a ^ p)) mul
  obtain ⟨v,hv⟩ := pow_surjective p u
  let e (i : ZMod p) := d i / v
  have eq (g : GK K) (i : ZMod p) : ratio y e g i =
      ratio y d g i / (spinK K g v / v) := by
    simp only [ratio,e,map_div]
    apply Additive.ofMul.injective
    simp only [ofMul_div]
    abel
  refine ⟨e,fun g i => ?_,fun g i => ?_⟩
  · rw [eq,div_pow,independent,div_pow,← map_pow,hv,hu]
    exact div_self' _
  · rw [eq,eq,div_div_div_cancel_right]


theorem descend_ratio (hy : LC₁ (𝓝) y) {d : ZMod p → qbarˣ}
    {w : GK K → ZMod p → ZMod p}
    (he : ∀ g i, ratio y d g (i+1) / ratio y d g i = rootChar p (w g i)) :
    ∃ a : GK K → ZMod p → ZMod p, ArrowCycle y (tateLine K p) a ∧
      ∀ g i, diff a g i = w g i := by
  obtain ⟨e,hp,hr⟩ := rescale hy d (fun g i => by rw [he,rootChar_pow])
  choose a ha using fun g i => rootChar_exists (hp g i)
  refine ⟨a,⟨?_,?_⟩,?_⟩
  · intro i
    apply IsLocallyConstant.desc _ _ _ (rootChar_inj p)
    simpa only [Function.comp_def,ha] using ratio_lc hy e i
  · intro g h i
    apply rootChar_inj p
    rw [ha,ratio_mul,AddChar.map_add_eq_mul,rootChar_spin,ha,ha]
  · intro g i
    apply rootChar_inj p
    rw [diff,AddChar.map_sub_eq_div,ha,ha,hr,he]

end ECPoints.Global.Procyclic.Relative
#print axioms ECPoints.Global.Procyclic.Relative.rescale
#print axioms ECPoints.Global.Procyclic.Relative.descend_ratio
