import MRField.Release.Bridge.ProcyclicClass
import MRField.Release.Bridge.DetectionClasses

/-!
# Reducing the divisor presentation to a finite one

Choose a finite rational support T covering S and clearing the class
group. Every divisor modulo S is then represented on the added places,
and every principal relation there comes from a T-unit. This does not
change the original quotient GKS S.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5200
namespace ECPoints.Global.Procyclic.Defect
open OAI.NumberTheory.Transcendence Arith Arith.Idele
open Filter

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  {S : Set (FinPlace K)} {t : Set Nat.Primes}

abbrev Extra (S : Set (FinPlace K)) (t : Set Nat.Primes) : Set (FinPlace K) :=
  Detection.support K t \ S

theorem clearing (p : ℕ) [Fact p.Prime] (hs : S.Finite) :
    ∃ t : Set Nat.Primes, t.Finite ∧ (⟨p,Fact.out⟩ : Nat.Primes) ∈ t ∧
      S ⊆ Detection.support K t ∧ Clears K t := by
  obtain ⟨r,hr,hc⟩ := exists_clears K
  let t := r ∪ FinPlace.resPrime '' S
  let q : Nat.Primes := ⟨p,Fact.out⟩
  refine ⟨insert q t,(hr.union (hs.image _)).insert _,Set.mem_insert _ _,
    fun v hv => ?_,hc.mono (Set.subset_union_left.trans (Set.subset_insert _ _))⟩
  exact Set.mem_insert_of_mem _ (Or.inr ⟨v,hv,rfl⟩)

theorem extra_finite (S : Set (FinPlace K)) (ht : t.Finite) : (Extra S t).Finite :=
  (Detection.support_finite K ht).sdiff

theorem valuation_zero (v : FinPlace K) (a : Kˣ) :
    valuation v a = 0 ↔ v.abv a = 1 := by
  rw [valuation_iff,neg_zero,zpow_zero]

theorem valuation_finite (a : Kˣ) : {v | valuation v a ≠ 0}.Finite := by
  apply eventually_cofinite.mp
  exact (Place.eventually_iff_fin.mp (Place.eventually_one a.ne_zero)).mono
    fun v hv => (valuation_zero v a).mpr hv

theorem unit_off (u : SUnits K t) (v : FinPlace K) (hv : v ∉ Detection.support K t) :
    valuation v u.val = 0 :=
  (valuation_zero v _).mpr (mem_SUnits.mp u.property v hv)

/-- Exact valuation matching outside the clearing support. -/
theorem realize_off (hc : Clears K t) (D : FinPlace K → ℤ) (fin : {v | D v ≠ 0}.Finite) :
    ∃ x : Kˣ, ∀ v ∉ Detection.support K t, valuation v x = D v := by
  let u : ∀ v : FinPlace K, (Place.fin v).Completionˣ := fun v => v.uniformizer ^ D v
  have fu : {v | u v ≠ 1}.Finite := by
    refine fin.subset (fun v hv he => ?_)
    change D v = 0 at he
    exact hv (by simp [u,he])
  obtain ⟨a,ha⟩ := match_units hc.clearsPow u fu
  refine ⟨a, fun v hv => (valuation_iff v a _).mpr ?_⟩
  rw [ha v hv,pow_one,FinPlace.norm_eq]
  simp only [u,v.ord_zpow,v.ord_uniformizer,mul_one]

/-- An element with outside valuations divisible by p differs from
a T-unit by a global p-th power. -/
theorem clear_power (hc : Clears K t) (a : Kˣ)
    (ha : ∀ v ∉ Detection.support K t, (valuation v a : ZMod p) = 0) :
    ∃ (u : SUnits K t) (x : Kˣ), u.val = a / x^p := by
  let D (v : FinPlace K) := valuation v a / p
  have fin : {v | D v ≠ 0}.Finite := (valuation_finite a).subset fun v hv e =>
    hv (by change valuation v a = 0 at e; simp [D,e])
  obtain ⟨x,hx⟩ := realize_off hc D fin
  have hu : a / x^p ∈ SUnits K t := by
    apply mem_SUnits.mpr
    intro v hv
    apply (valuation_zero ..).mp
    rw [valuation_div,valuation_pow,hx v hv,sub_eq_zero]
    exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (ha v hv))).symm
  exact ⟨⟨_,hu⟩,x,rfl⟩

theorem clear_relation (hc : Clears K t) (a : Kˣ)
    (ha : ∀ v ∉ Detection.support K t, (valuation v a : ZMod p) = 0) :
    ∃ u : SUnits K t, ∀ v, (valuation v u.val : ZMod p) = (valuation v a : ZMod p) := by
  obtain ⟨u,x,hx⟩ := clear_power hc a ha
  refine ⟨u,fun v => ?_⟩
  rw [hx,valuation_div,valuation_pow,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_self,zero_mul,sub_zero]

end ECPoints.Global.Procyclic.Defect
#print axioms ECPoints.Global.Procyclic.Defect.clearing
#print axioms ECPoints.Global.Procyclic.Defect.clear_power
