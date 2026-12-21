import Bridge.CyclicTranslation

/-!
# A coherent choice at the omitted places of the base field

At almost all places we can and do take an unramified primitive.
The normalization is z(1,1), so no normalization assumption on the
input cycle is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Procyclic Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization
open Function Filter Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  (S : Set (FinPlace K)) (z : cycles (tateLine K p) (𝓝))

def RegularAt (v : FinPlace K) : Prop :=
  ∃ b : localGal K (pointAt v) → ZMod p, LC₁ (𝓝) b ∧
    s1 ((tateLine K p).comp (resK K (pointAt v))) b =
      (fun x y => z.val (resK K (pointAt v) x) (resK K (pointAt v) y)) ∧
    ∀ i : localGal K (pointAt v), i.val ∈ inertia v.resPrime.val → b i = z.val 1 1

theorem regular_cofinite : ∀ᶠ v : FinPlace K in cofinite, RegularAt z v := by
  obtain ⟨hz,hd⟩ := mem_cycles.mp z.property
  have h := (scalar_cycle (lc_tateLine K p) hz hd).eventually_K
  refine ((residuePrime_cofinite K).eventually h).mono fun v hv => ?_
  obtain ⟨b,hb,db,hi,_⟩ := hv (pointAt v)
  exact ⟨b,hb,db,hi⟩

structure Outside where
  val : ∀ v : FinPlace K, v ∉ S → localGal K (pointAt v) → ZMod p
  lc : ∀ v hv, LC₁ (𝓝) (val v hv)
  db : ∀ v hv, s1 ((tateLine K p).comp (resK K (pointAt v))) (val v hv) =
    fun x y => z.val (resK K (pointAt v) x) (resK K (pointAt v) y)
  regular : ∀ v hv, RegularAt z v →
    ∀ i : localGal K (pointAt v), i.val ∈ inertia v.resPrime.val → val v hv i = z.val 1 1

theorem choose_outside (hu : Supported S ((absoluteConditions K p).cls z)) :
    Nonempty (Outside S z) := by
  have h (v : FinPlace K) (hv : v ∉ S) :
      ∃ b : localGal K (pointAt v) → ZMod p, LC₁ (𝓝) b ∧
      s1 ((tateLine K p).comp (resK K (pointAt v))) b =
        (fun x y => z.val (resK K (pointAt v) x) (resK K (pointAt v) y)) ∧
      (RegularAt z v → ∀ i : localGal K (pointAt v),
        i.val ∈ inertia v.resPrime.val → b i = z.val 1 1) := by
    by_cases h : RegularAt z v
    · obtain ⟨b,hb,db,e⟩ := h
      exact ⟨b,hb,db,fun _ => e⟩
    have off := hu _ (pointAt v) (by simpa only [finPlace_pointAt] using hv)
    obtain ⟨b,hb,db⟩ := (restrict_zero (pointAt v) z).mp off
    exact ⟨b,hb,db,fun h' => (h h').elim⟩
  choose b hb using h
  exact ⟨⟨b,fun v hv => (hb v hv).1,fun v hv => (hb v hv).2.1,
    fun v hv => (hb v hv).2.2⟩⟩

omit [NumberField K] in
theorem first_identity (g : GK K) : z.val 1 g = z.val 1 1 := by
  have e := congrFun (congrFun (congrFun (mem_cycles.mp z.property).2 1) 1) g
  simp only [Boundary.d₂,map_one,one_mul,sub_self,zero_add,Pi.zero_apply,sub_eq_zero] at e
  exact e

omit [NumberField K] in
theorem second_identity (g : GK K) : z.val g 1 = tateLine K p g * z.val 1 1 := by
  have e := congrFun (congrFun (congrFun (mem_cycles.mp z.property).2 g) 1) 1
  simp only [Boundary.d₂,mul_one,Pi.zero_apply] at e
  linear_combination -e

/-- One open normal subgroup controls both arguments and all conjugates. -/
theorem translate_cofinite :
    ∀ᶠ v : FinPlace K in cofinite, ∀ i ∈ inertiaGroup v, ∀ g,
      translate z.val g i (z.val 1 1) = z.val 1 1 := by
  obtain ⟨N,w,hw⟩ := finite_two (mem_cycles.mp z.property).1
  have hN : (N.toSubgroup : Set (GK K)) ∈ 𝓝 1 := N.isOpen.mem_nhds (one_mem N.toSubgroup)
  refine ((residuePrime_cofinite K).eventually (eventually_resK_mem K hN)).mono ?_
  rintro v hv i ⟨a,ha,rfl⟩ g
  let π := QuotientGroup.mk' N.toSubgroup
  have h : π (resK K (pointAt v) a) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (hv (pointAt v) a ha)
  have he (x y) : z.val x y = w (π x) (π y) := (hw x y).symm
  have hi : z.val g (resK K (pointAt v) a) = z.val g 1 := by rw [he,he g 1,h,map_one]
  have hj : z.val (g * resK K (pointAt v) a * g⁻¹) g = z.val 1 g := by
    rw [he,he 1 g,map_mul,map_mul,map_inv,h,mul_one,mul_inv_cancel,map_one]
  rw [translate,hi,hj,first_identity z g,second_identity z g]
  abel

end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.choose_outside
#print axioms ECPoints.Global.Cyclic.translate_cofinite
