import Bridge.LocalExtensionPoints
import Bridge.LocalLattice
import OAI.NumberTheory.RankCircuits.XL.Reef.Transport

/-!
# A normal basis lattice inside elliptic points

A finite Galois extension of ℚ_q gives a small normal-basis lattice in its
additive group. Pull it back through the local logarithm. The resulting
finite-index embedding is equivariant without a tameness assumption.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.RankCircuits.XL.Reef
open IntermediateField
namespace Extension

section Natural
open Origin
variable {L : Type*} [NontriviallyNormedField L] [CharZero L] [ProperSpace L]
  (E : WeierstrassCurve ℚ) [E.IsElliptic]

lemma acts_near_zero (σ : L →+* L) (hσ : Continuous σ) :
    ∀ᶠ t in 𝓝 (0:L), point (spread E L) (σ t) = Pt.act σ (point (spread E L) t) := by
  let W := spread E L
  have h := (equation W).mono (fun t ht => spec W t ht)
  have h₁ : ∀ᶠ t in 𝓝 (0:L), patch (Pt.act σ (point W t)) := by
    filter_upwards [h] with t ht
    rcases ht.1 with ht|ht
    · exact Or.inl (by rw [ht,map_zero])
    · exact Or.inr (by rw [Pt.y_act];exact (map_ne_zero σ).mpr ht)
  have h₂ : Tendsto (fun t => par (Pt.act σ (point W t))) (𝓝 0) (𝓝 0) := by
    have f := hσ.tendsto (0:L)
    rw [map_zero] at f
    apply f.congr'
    filter_upwards [h] with t ht
    rw [par, Pt.x_act,Pt.y_act,← map_div₀]
    exact congrArg σ ht.2.1.symm
  have h₃ : Tendsto (fun t => Origin.ht (Pt.act σ (point W t))) (𝓝 0) (𝓝 0) := by
    have f := (hσ.tendsto _).comp (sd_w W).continuous.tendsto
    rw [w_zero,map_zero] at f
    apply f.congr'
    filter_upwards [h] with t ht
    rw [Function.comp_apply,← ht.2.2]
    simp [Origin.ht]
  filter_upwards [recover_limit W h₁ h₂ h₃,h] with t hv ht
  have e : par (Pt.act σ (point W t)) = σ t := by
    rw [par,Pt.x_act,Pt.y_act,← map_div₀]
    exact congrArg σ ht.2.1
  rw [e] at hv
  exact hv

end Natural

section Galois
variable {q : ℕ} [Fact q.Prime] {L : Type} [NormedField L] [NormedAlgebra ℚ_[q] L]
    [CharZero L] [FiniteDimensional ℚ_[q] L] [IsGalois ℚ_[q] L]
    {H : Type} [Group H] (u : H ≃* Gal(L/ℚ_[q]))
    (E : WeierstrassCurve ℚ) [E.IsElliptic]

theorem normal :
    ∃ j : (H → ℤ_[q]) →+ Pt (spread E L), Function.Injective j ∧ j.range.FiniteIndex ∧
      ∀ g x, Pt.act (u g : L →+* L) (j x) = j (fun t => x (g⁻¹*t)) := by
  let : NontriviallyNormedField L := nt q L
  let : ProperSpace L := FiniteDimensional.proper ℚ_[q] L
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[q]
  let : Finite H := Finite.of_equiv _ u.symm.toEquiv
  let W := spread E L
  have iso (g : H) : Isometry (u g : L →+* L) :=
    OAI.NumberTheory.Transcendence.Arith.Local.isometry_algHom (u g).toAlgHom
  have compat : ∀ᶠ t in 𝓝 (0:L), ∀ g : H, Origin.point W (u g t) =
      Pt.act (u g : L →+* L) (Origin.point W t) :=
    eventually_all.mpr fun g => acts_near_zero E _ (iso g).continuous
  obtain ⟨r,D,act⟩ := (chart W).exists_logDisk
    (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) (Local.norm_p_lt_one q L) compat
  obtain ⟨i,inj,hs,op,he⟩ := ECPoints.Local.Lattice.small_lattice u D.pos
  have hi (x : H → ℤ_[q]) : i x ∈ Set.range D.log := by
    rw [D.range_log,Metric.mem_closedBall,dist_zero_right]
    exact (hs _).le
  refine ⟨D.embed i hi,D.embed_injective i hi inj,D.embed_index i hi op,?_⟩
  intro g x
  apply D.embed_natural i hi (Pt.act (u g : L →+* L)) _ (iso g).continuous _ _ x _ (he _ _).symm
  · intro y
    change Origin.par _ = (u g : L →+* L) (Origin.par y)
    rw [Origin.par,Origin.par,Pt.x_act,Pt.y_act,map_div₀]
  · intro y hy
    obtain ⟨e,h⟩ := D.coord hy
    have h' : ‖u g ((chart W).par y)‖ ≤ r := by
      have h0 := (iso g).dist_eq ((chart W).par y) 0
      rw [map_zero,dist_zero_right,dist_zero_right] at h0
      exact h0.trans_le h
    have aux := act _ h g
    change (chart W).pt _ = Pt.act (u g : L →+* L) ((chart W).pt _) at aux
    rw [e] at aux
    rw [← aux]
    exact D.contains h'

end Galois

end Extension

/-- A regular lattice inside an absolute point module. The finite set
condition concerns just the points fixed by N, the field of definition. -/
structure NormalLattice {G A : Type*} [Group G] [AddCommGroup A]
    (N : Subgroup G) [N.Normal] (a : G → AddMonoid.End A)
    (Z : Type*) [AddCommGroup Z] where
  j : ((G ⧸ N) → Z) →+ A
  inj : Function.Injective j
  act : ∀ g x, a g (j x) = j (fun t => x ((g : G ⧸ N)⁻¹*t))
  finite : (Set.range (fun x : {x : A // ∀ g ∈ N, a g x = x} =>
    QuotientAddGroup.mk' j.range x.val)).Finite

section Absolute
variable {q : ℕ} [Fact q.Prime] {K : Type} [NormedField K] [CharZero K]
    [NormedAlgebra ℚ_[q] K] [IsAlgClosure ℚ_[q] K]
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (N : Subgroup Gal(K/ℚ_[q])) [N.Normal] (hN : IsOpen (N : Set Gal(K/ℚ_[q])))

omit [E.IsElliptic] [IsAlgClosure ℚ_[q] K] [N.Normal] in
lemma fixed_points (x : Pt (spread E K))
    (h : ∀ g ∈ N, Pt.act (g : K →+* K) x = x) :
    ∃ y : Pt (spread E (fixedField N)), Pt.act (fixedField N).val.toRingHom y = x := by
  apply Pt.exists_act
  · have hx : x.x ∈ fixedField N := (mem_fixedField_iff N _).mpr fun g hg =>
      (Pt.x_act (g : K →+* K) x).symm.trans (congrArg Pt.x (h g hg))
    exact ⟨⟨x.x,hx⟩,rfl⟩
  · have hy : x.y ∈ fixedField N := (mem_fixedField_iff N _).mpr fun g hg =>
      (Pt.y_act (g : K →+* K) x).symm.trans (congrArg Pt.y (h g hg))
    exact ⟨⟨x.y,hy⟩,rfl⟩

include hN in
theorem absolute_normal :
    Nonempty (NormalLattice N (fun g => Pt.act (A := E) (g : K →+* K)) ℤ_[q]) := by
  let H := Gal(K/ℚ_[q]) ⧸ N
  let u : H ≃* Gal((fixedField N)/ℚ_[q]) :=
    InfiniteGalois.normalAutEquivQuotient ⟨N,N.isClosed_of_isOpen hN⟩
  have : FiniteDimensional ℚ_[q] (fixedField N) := by
    apply (InfiniteGalois.isOpen_iff_finite _).mp
    have h : (fixedField N).fixingSubgroup = N :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨N,N.isClosed_of_isOpen hN⟩
    rw [h]
    exact hN
  obtain ⟨i,hi,hf,ha⟩ := Extension.normal u E
  let f := (fixedField N).val.toRingHom
  let b := Pt.act (A := E) f
  refine ⟨⟨b.comp i, (Pt.act_injective f).comp hi, ?_, ?_⟩⟩
  · intro g x
    simp only [AddMonoidHom.comp_apply]
    rw [← ha (g : H) x]
    change Pt.act _ (Pt.act f _) = Pt.act f (Pt.act _ _)
    rw [Pt.act_act,Pt.act_act]
    exact congrArg (fun j => Pt.act j (i x)) (RingHom.ext (fun a =>
      (AlgEquiv.restrictNormalHom_apply (fixedField N) g a).symm))
  · let π := QuotientAddGroup.mk' (b.comp i).range
    let lift := QuotientAddGroup.lift i.range (π.comp b) (by
      rintro _ ⟨y,rfl⟩
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨y,rfl⟩)
    apply (Set.finite_range lift).subset
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := fixed_points E N x.val x.property
    exact ⟨QuotientAddGroup.mk y,congrArg π hy⟩

end Absolute
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Extension.normal
#print axioms ECPoints.PadicChart.absolute_normal
