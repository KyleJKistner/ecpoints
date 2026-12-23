import MRField.Release.Bridge.ProcyclicUnramified
import MRField.Release.Bridge.LocalScalar
import MRField.Release.Bridge.BarFactors
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# A single finite quotient for a continuous cochain

A compact tube about the identity gives a uniform right-translation
neighborhood. For a product of identical profinite groups we can use a
single open normal subgroup in every coordinate. Even the index set
need not be finite. The codomain is any set with locally constant map.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ECPoints.Global.Procyclic
open Function Filter Selmer.Primitive
open scoped Topology

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem uniform_right {f : G → V} (hf : IsLocallyConstant f) :
    ∃ U ∈ 𝓝 (1 : G), ∀ x y, y ∈ U → f (x*y) = f x := by
  have h : IsLocallyConstant (fun u x : G => f (x*u)) :=
    lc_family (f := fun z : G × G => f (z.2*z.1))
      (hf.comp_continuous (continuous_snd.mul continuous_fst))
  exact ⟨_,h.eventually_eq 1,fun x _ hy => (congrFun hy x).trans (congrArg f (mul_one x))⟩

/-- A shared identity neighborhood for both arguments of an archive cochain. -/
theorem uniform_two {z : G → G → V} (hz : LC₂ (𝓝) z) :
    ∃ U ∈ 𝓝 (1 : G), ∀ g h i j, i ∈ U → j ∈ U → z (g*i) (h*j) = z g h := by
  obtain ⟨W,hW,e⟩ := uniform_right (ECPoints.LocalCup.lc_iff z |>.mp hz)
  obtain ⟨A,hA,B,hB,h⟩ := mem_nhds_prod_iff.mp hW
  exact ⟨A ∩ B, inter_mem hA hB, fun g k i j hi hj =>
    e (g,k) (i,j) (@h (i,j) ⟨hi.1,hj.2⟩)⟩

variable [TotallyDisconnectedSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem descent_two {H : Type} [Group H] {r : G →* H} (hr : Surjective r)
    {z : G → G → V} (hz : Factors₂ r z) :
    ∃ w : H → H → V, ∀ g h, w (r g) (r h) = z g h := by
  obtain ⟨s,hs⟩ := hr.hasRightInverse
  exact ⟨fun x y => z (s x) (s y),fun g h => hz (hs (r g)) (hs (r h))⟩

private theorem normal_inside {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ N : OpenNormalSubgroup G, (N : Set G) ⊆ U := by
  obtain ⟨W,hW,op,mem⟩ := mem_nhds_iff.mp hU
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op mem
  exact ⟨N,hN.trans hW⟩

/-- Both variables of a continuous two-cochain use one finite quotient. -/
theorem finite_two {z : G → G → V} (hz : LC₂ (𝓝) z) :
    ∃ N : OpenNormalSubgroup G, ∃ w : G ⧸ N.toSubgroup → G ⧸ N.toSubgroup → V,
      ∀ g h : G, w g h = z g h := by
  obtain ⟨U,hU,e⟩ := uniform_two hz
  obtain ⟨N,hN⟩ := normal_inside hU
  refine ⟨N, descent_two (QuotientGroup.mk'_surjective N.toSubgroup) ?_⟩
  intro g g' h h' hg hh
  obtain ⟨i,hi,rfl⟩ := (QuotientGroup.mk'_eq_mk' _).mp hg
  obtain ⟨j,hj,rfl⟩ := (QuotientGroup.mk'_eq_mk' _).mp hh
  exact (e g h i j (hN hi) (hN hj)).symm


/-- An arbitrary product of copies of G. A locally constant map only needs
finitely many coordinates and one finite quotient common to them all. -/
theorem finite_tuple {ι : Type} {f : (ι → G) → V} (hf : IsLocallyConstant f) :
    ∃ (J : Set ι) (_ : J.Finite) (N : OpenNormalSubgroup G)
      (w : (J → G ⧸ N.toSubgroup) → V), ∀ x : ι → G, w (fun i => x i.val) = f x := by
  classical
  obtain ⟨U,hU,e⟩ := uniform_right hf
  rw [nhds_pi] at hU
  obtain ⟨J,hJ,t,ht,sub⟩ := Filter.mem_pi.mp hU
  have hW : (⋂ i ∈ J, t i) ∈ 𝓝 (1 : G) := (biInter_mem hJ).mpr (fun i _ => ht i)
  obtain ⟨N,hN⟩ := normal_inside hW
  obtain ⟨s,hs⟩ := (QuotientGroup.mk'_surjective N.toSubgroup).hasRightInverse
  let l (a : J → G ⧸ N.toSubgroup) (i : ι) : G := if h : i ∈ J then s (a ⟨i,h⟩) else 1
  refine ⟨J,hJ,N,fun a => f (l a),?_⟩
  intro x
  let y := l (fun i => x i.val)
  have hy : x⁻¹ * y ∈ U := by
    apply sub
    intro i hi
    have h : QuotientGroup.mk' N.toSubgroup (y i) = QuotientGroup.mk' N.toSubgroup (x i) := by
      dsimp only [y,l]
      rw [dite_eq_left hi]
      exact hs _
    have hxy : (x i)⁻¹ * y i ∈ N.toSubgroup := QuotientGroup.eq.mp h.symm
    exact Set.mem_iInter₂.mp (hN hxy) i hi
  have r := e x _ hy
  rw [mul_inv_cancel_left] at r
  exact r

end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.finite_two
#print axioms ECPoints.Global.Procyclic.finite_tuple
