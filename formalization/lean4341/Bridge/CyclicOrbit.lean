import Bridge.CyclicAbsolute

/-!
# Decomposition orbits for the ramification correction

Choose one transporter per place in the extension field. It fixes the
pointed Frobenius data and the place upstairs. Equality of upstairs
places then gives a double-coset factorization. This works for arbitrary
finite extensions, without a normality hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Filter Topology Function
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (hKL : K ≤ L)
local notation "r" => Subgroup.inclusion (GK_antitone hKL)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

variable (L) in
lemma conjugator {ι : qbar →+* Qpbar p} {κ : qbar →+* Qpbar q}
    (h : finPlace K ι = finPlace K κ) :
    ∃ s : GK K, ConjFrob ι κ s ∧
      finPlace L (ι.comp ((s⁻¹ : GK K) : GQ).toRingHom) = finPlace L κ := by
  have e : p = q := (resPrime_finPlace K ι).symm.trans (h ▸ resPrime_finPlace K κ)
  subst q
  obtain ⟨g,δ,rfl⟩ := samePlace_iff_orbit.mp ((finPlace_eq_iff ..).mp h)
  refine ⟨δ⁻¹,ConjFrob.symm ?_,?_⟩
  · exact fun x => (isGeoFrobK_post ..).trans (isGeoFrobK_pre ..)
  · rw [inv_inv]
    exact (finPlace_eq_iff ..).mpr (samePlace_post L _ g)

lemma exists_transporter (w : FinPlace L) :
    ∃ s : GK K, ConjFrob (pointAt (w.comap (inc hKL))) (pointAt w) s ∧
      finPlace L ((pointAt (w.comap (inc hKL))).comp
        ((s⁻¹ : GK K) : GQ).toRingHom) = w := by
  have h : finPlace K (pointAt (w.comap (inc hKL))) = finPlace K (pointAt w) := by
    rw [← comap_finPlace (pointAt w) hKL,finPlace_pointAt,finPlace_pointAt]
  obtain ⟨s,hs,e⟩ := conjugator L h
  exact ⟨s,hs,e.trans (finPlace_pointAt w)⟩

def transporter (w : FinPlace L) : GK K := (exists_transporter hKL w).choose

lemma transporter_conj (w : FinPlace L) :
    ConjFrob (pointAt (w.comap (inc hKL))) (pointAt w) (transporter hKL w) :=
  (exists_transporter hKL w).choose_spec.1

lemma transporter_place (w : FinPlace L) :
    finPlace L ((pointAt (w.comap (inc hKL))).comp
      (((transporter hKL w)⁻¹ : GK K) : GQ).toRingHom) = w :=
  (exists_transporter hKL w).choose_spec.2


omit [NumberField K] in
lemma orbit_factor_at (ι : qbar →+* Qpbar p) (g s : GK K)
    (h : finPlace L (ι.comp ((g⁻¹ : GK K) : GQ).toRingHom) =
      finPlace L (ι.comp ((s⁻¹ : GK K) : GQ).toRingHom)) :
    ∃ (a : GK L) (d : localGal K ι), g = (r) a * s * resK K ι d := by
  obtain ⟨d,a,hd⟩ := samePlace_iff_orbit.mp ((finPlace_eq_iff ..).mp h)
  have e : resQ ι d * g.val⁻¹ * a.val = s.val⁻¹ := by
    apply AlgEquiv.ext
    intro x
    apply ι.injective
    change ι (resQ ι d ((g.val⁻¹) (a.val x))) = _
    rw [resQ_apply]
    exact DFunLike.congr_fun hd x
  have m : resQ ι d = s.val⁻¹ * a.val⁻¹ * g.val := by
    rw [← e]
    group
  have hdK : d ∈ localGal K ι := by
    rw [mem_localGal,m]
    exact (GK K).mul_mem ((GK K).mul_mem ((GK K).inv_mem s.property)
      ((GK K).inv_mem ((r) a).property)) g.property
  refine ⟨a,⟨d,hdK⟩,Subtype.ext ?_⟩
  change g.val = a.val * s.val * resQ ι d
  rw [m]
  group

theorem orbit_factor (v : FinPlace K) (g : GK K) :
    ∃ w : FinPlace L, w.comap (inc hKL) = v ∧
      ∃ (a : GK L) (d : localGal K (pointAt v)),
        g = (r) a * transporter hKL w * resK K (pointAt v) d := by
  let w := finPlace L ((pointAt v).comp ((g⁻¹ : GK K) : GQ).toRingHom)
  have e : w.comap (inc hKL) = v := by
    unfold w
    rw [comap_finPlace]
    exact ((finPlace_eq_iff ..).mpr (samePlace_pre (pointAt v) g⁻¹)).symm.trans
      (finPlace_pointAt v)
  refine ⟨w,e,orbit_factor_at hKL _ _ _ ?_⟩
  have a := transporter_place hKL w
  rw [e] at a
  exact a.symm

theorem transport_inertia (S : Set (FinPlace K)) (unram : ramKernel S ≤ GKrel K L)
    (w : FinPlace L) (hw : w.comap (inc hKL) ∉ S)
    (i : GK K) (hi : i ∈ inertiaGroup (w.comap (inc hKL))) :
    ∃ j ∈ inertiaGroup w, (r) j = transporter hKL w * i * (transporter hKL w)⁻¹ := by
  have hm := Subgroup.Normal.conj_mem (inferInstance : (ramKernel S).Normal) i
    (inertiaGroup_le_ramKernel S hw hi) (transporter hKL w)
  have h := ((transporter_conj hKL w).inertia i).mp hi
  obtain ⟨g,hg,e⟩ := h
  have hL : resK K (pointAt w) g ∈ GKrel K L :=
    e.symm ▸ (show MulAut.conj (transporter hKL w) i ∈ GKrel K L from unram hm)
  let j : localGal L (pointAt w) := ⟨g.val,(mem_localGal L (pointAt w)).mpr hL⟩
  exact ⟨resK L (pointAt w) j,⟨j,hg,rfl⟩,e⟩

section Lift

variable (w : FinPlace L)
local notation "jL" => pointAt w
local notation "jK" => pointAt (w.comap (inc hKL))
local notation "s" => transporter hKL w

lemma transport_exists (j : localGal L (jL)) :
    ∃ d : localGal K (jK), (r) (resK L (jL) j) = MulAut.conj (s) (resK K (jK) d) := by
  have h : (r) (resK L (jL) j) ∈ decompAt K (jL) :=
    ⟨Subgroup.inclusion (localGal_antitone (jL) hKL) j,rfl⟩
  obtain ⟨d,hd⟩ := ((transporter_conj hKL w).symm.decomp _).mp h
  refine ⟨d,?_⟩
  rw [hd,map_inv,MulAut.apply_inv_self]

def transportLocal : localGal L (jL) →* localGal K (jK) where
  toFun j := (transport_exists hKL w j).choose
  map_one' := by
    apply resK_injective K (jK)
    apply (MulAut.conj (s)).injective
    rw [← (transport_exists hKL w 1).choose_spec,map_one,map_one,map_one,map_one]
  map_mul' a b := by
    apply resK_injective K (jK)
    apply (MulAut.conj (s)).injective
    rw [← (transport_exists hKL w (a*b)).choose_spec,map_mul,map_mul,map_mul,map_mul,
      ← (transport_exists hKL w a).choose_spec,← (transport_exists hKL w b).choose_spec]

lemma transportLocal_apply (j : localGal L (jL)) :
    (r) (resK L (jL) j) = MulAut.conj (s) (resK K (jK) (transportLocal hKL w j)) :=
  (transport_exists hKL w j).choose_spec


lemma continuous_transportLocal : Continuous (transportLocal hKL w) := by
  apply (isClosedEmbedding_resK K (jK)).isEmbedding.continuous_iff.mpr
  have e : (resK K (jK)) ∘ (transportLocal hKL w) = fun j =>
      (s)⁻¹ * (r) (resK L (jL) j) * (s) := by
    funext j
    rw [transportLocal_apply hKL w,MulAut.conj_apply]
    simp [Function.comp_apply,mul_assoc]
  rw [e]
  have c : Continuous (r) := continuous_subtype_val.subtype_mk _
  exact (continuous_const.mul (c.comp (continuous_resK L (jL)))).mul continuous_const

omit [NumberField K] in
lemma resK_inertia_iff (ι : qbar →+* Qpbar p) (d : localGal K ι) :
    resK K ι d ∈ inertiaAt K ι ↔ d.val ∈ inertia p := by
  constructor
  · rintro ⟨g,hg,e⟩
    exact resK_injective K ι e ▸ (show g.val ∈ inertia p from hg)
  · exact fun h => ⟨d,h,rfl⟩

lemma transportLocal_inertia_iff (j : localGal L (jL)) :
    (transportLocal hKL w j).val ∈ inertia (w.comap (inc hKL)).resPrime ↔
      j.val ∈ inertia w.resPrime := by
  rw [← resK_inertia_iff,(transporter_conj hKL w).inertia,← transportLocal_apply]
  exact resK_inertia_iff (jL) (Subgroup.inclusion (localGal_antitone (jL) hKL) j)

lemma transportLocal_inertia (j : localGal L (jL)) (hj : j.val ∈ inertia w.resPrime) :
    (transportLocal hKL w j).val ∈ inertia (w.comap (inc hKL)).resPrime :=
  (transportLocal_inertia_iff hKL w j).mpr hj

end Lift
end ECPoints.Global.Cyclic
#print axioms ECPoints.Global.Cyclic.orbit_factor
#print axioms ECPoints.Global.Cyclic.transport_inertia
#print axioms ECPoints.Global.Cyclic.continuous_transportLocal
#print axioms ECPoints.Global.Cyclic.transportLocal_inertia
