import MRField.Release.Bridge.ProcyclicValuation

/-!
# Tate cocycles and the normalized inertia coordinate

The Kummer formula on outside inertia holds even over fields not
containing the p-th roots of unity. Hilbert 90 yields a global Kummer
element for every absolute cocycle, with equality on inertia. Equality
on the full group additionally uses a trivial Tate action.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5100
namespace ECPoints.Global.Procyclic.Defect
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Selmer.Primitive Selmer.Bar Relative
open scoped Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  {v : FinPlace K} {i : GK K}

theorem cocycle_eq_of_valuation (hn : ¬v.resPrime.val ∣ p) {a b : Kˣ}
    (he : valuation v a = valuation v b) (hi : i ∈ inertiaGroup v) :
    Kummer.cocycle p a i = Kummer.cocycle p b i := by
  have div : (p : ℤ) ∣ valuation (finPlace K (pointAt v)) (a/b) := by
    rw [finPlace_pointAt,valuation_div,he,sub_self]
    exact dvd_zero _
  let x := CFT.Kummer.root p a
  let y := CFT.Kummer.root p b
  have hx : (x/y)^p = inclQbar K (a/b : Kˣ) := by
    rw [Units.val_div_eq_div_val,map_div₀,div_pow,CFT.Kummer.root_pow,CFT.Kummer.root_pow]
  obtain ⟨g,hg,rfl⟩ := hi
  have hf := CFT.Kummer.inertia_fix (pointAt v) hn (a/b) div hx
    (g := g.val) ⟨hg,g.property⟩
  have ny : y ≠ 0 := CFT.Kummer.root_ne _
  have nx : x ≠ 0 := CFT.Kummer.root_ne _
  rw [map_div₀,div_eq_div_iff ((map_ne_zero _).mpr ny) ny] at hf
  apply injective_tateChar p
  rw [Kummer.char_eq,Kummer.char_eq,CFT.Kummer.value,CFT.Kummer.value,
    div_eq_div_iff nx ny]
  exact hf.trans (mul_comm x _)

theorem cocycle_tame (hn : ¬v.resPrime.val ∣ p) (a : Kˣ) (hi : i ∈ inertiaGroup v) :
    Kummer.cocycle p a i = (valuation v a : ZMod p) * tame p v i := by
  have e : valuation v a = valuation v (parameter v ^ valuation v a) := by
    rw [valuation_zpow,valuation_parameter,mul_one]
  rw [cocycle_eq_of_valuation hn e hi,cocycle_zpow i (inertia_tate hn hi)]
  rfl

theorem eta_eq_of_valuation {S : Set (FinPlace K)}
    (away : ∀ w ∉ S, ¬(FinPlace.resPrime w).val ∣ p) {D : FinPlace K → ℤ}
    (R : DivisorRoot p D) (hv : v ∉ S) {a : Kˣ} (ha : valuation v a = D v)
    (hi : i ∈ inertiaGroup v) : R.eta i = Kummer.cocycle p a i := by
  let ι := pointAt v
  let x : (Qpbar v.resPrime.val)ˣ := Units.mk0 (ι (CFT.Kummer.root p a))
    ((map_ne_zero _).mpr (CFT.Kummer.root_ne _))
  have h : x.val^p = ι (inclQbar K a) := by
    change ι (CFT.Kummer.root p a) ^ p = _
    rw [← map_pow,CFT.Kummer.root_pow]
  have hx : x.val^p ∈ localField K ι := by
    rw [h]
    exact emb_mem_localField K ι _ a.val.property
  have he : ‖x.val^p‖ = (finPlace K ι).step ^ (-D (finPlace K ι)) := by
    rw [h]
    change ‖emb K ι a‖ = _
    rw [← abv_finPlace,show finPlace K ι = v from finPlace_pointAt v]
    exact (valuation_iff v a _).mp ha
  obtain ⟨g,hg,rfl⟩ := hi
  have hp : finPlace K ι ∉ S := by unfold ι; rwa [finPlace_pointAt]
  apply injective_tateChar p
  apply ι.injective
  rw [R.eta_witness away ι hp hx he g hg]
  change (g.val (ι (CFT.Kummer.root p a)) / ι (CFT.Kummer.root p a))^R.d =
    ι (tateChar p (Kummer.cocycle p a (resK K ι g)))
  rw [← Kummer.char_local,← map_pow,← AddChar.map_nsmul_eq_pow,
    nsmul_eq_mul,R.residue,one_mul]

theorem eta_tame {S : Set (FinPlace K)} (away : ∀ w ∉ S, ¬(FinPlace.resPrime w).val ∣ p)
    {D : FinPlace K → ℤ} (R : DivisorRoot p D) (hv : v ∉ S) (hi : i ∈ inertiaGroup v) :
    R.eta i = (D v : ZMod p) * tame p v i := by
  obtain ⟨a,ha⟩ := valuation_exists v (D v)
  rw [eta_eq_of_valuation away R hv ha hi,cocycle_tame (away v hv) a hi,ha]

/-- Exact comparison on every element fixing the p-th roots of unity. -/
theorem kummer_on_kernel {f : GK K → ZMod p} (hf : LC₁ (𝓝) f)
    (df : s1 (tateLine K p) f = 0) :
    ∃ a : Kˣ, ∀ g : GK K, tateLine K p g = 1 → f g = Kummer.cocycle p a g := by
  have lc := ((IsLocallyConstant.iff_eventually_eq _).mpr hf).comp (rootChar p)
  have mul (g h : GK K) : rootChar p (f (g*h)) =
      spinK K g (rootChar p (f h)) * rootChar p (f g) := by
    have m := congrFun (congrFun df g) h
    rw [s1,Pi.zero_apply,Pi.zero_apply,sub_add_eq_add_sub,sub_eq_zero] at m
    rw [← m,AddChar.map_add_eq_mul,rootChar_spin]
  obtain ⟨x,hx⟩ := hilbert (GK K).subtype continuous_subtype_val
    (GK K).subtype_injective _ lc mul
  have fixed (g : GK K) : spinK K g (x^p) = x^p := by
    rw [map_pow,← div_eq_one,← div_pow]
    have e : rootChar p (f g) = spinK K g x / x := hx g
    rw [← e,rootChar_pow]
  obtain ⟨a,ha⟩ := invariant_unit fixed
  refine ⟨a,fun g hg => rootChar_inj p ?_⟩
  rw [ratio_eq g hg ha.symm]
  exact hx g

theorem kummer_all (fix : ∀ g, tateLine K p g = 1)
    {f : GK K → ZMod p} (hf : LC₁ (𝓝) f) (df : s1 (tateLine K p) f = 0) :
    ∃ a : Kˣ, ∀ g : GK K, f g = Kummer.cocycle p a g := by
  obtain ⟨a,h⟩ := kummer_on_kernel hf df
  exact ⟨a,fun g => h g (fix g)⟩

end ECPoints.Global.Procyclic.Defect
#print axioms ECPoints.Global.Procyclic.Defect.eta_tame
#print axioms ECPoints.Global.Procyclic.Defect.kummer_on_kernel
