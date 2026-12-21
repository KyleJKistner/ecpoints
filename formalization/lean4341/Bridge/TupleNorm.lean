import Bridge.TupleCharacter
import Selmer.LocalNorm

/-!
# Local norm intersection in the actual residual cohomology

Instantiate the archive's LocalNorm.Data with the group of all tuples.
Identify its norm criterion with membership in the cyclic Kummer
subspace of the local H¹ used by the residual rows. The formula is
valid at every reduction type, at p and even for the split character.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology

set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Selmer.SwitchRing.Frame Arithmetic KummerPreimage Primitive
open Selmer.ResidualRows Selmer.Bar Selmer.ContinuousFibre Selmer.FibreSubgroup
open ECPoints.Curve ECPoints.Local.Unramified
open scoped Fin.NatCast Fin.CommRing ECPoints.Tate

namespace Twist
namespace Norm
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
  (χ : Additive (GLoc q) →+ Fin p.val)
local notation "V" => Leaf p
local notation "k" => ZMod p
local notation "I" => Fin p.val
local notation "Z" => placeCycles (localRep E p q) (𝓝)

local notation "A" => localGeom E q
local notation "U" => localPoints E q
local notation "M" => localAction E q
local notation "jQ" => rationalMap E q
local notation "π" => Submodule.mkQ (placeBoundaries (localRep E p q) (𝓝))

def permute : GLoc q →* AddMonoid.End (I → A) where
  toFun g := AddMonoidHom.mk' (fun x i => M g (x (i - χ (.ofMul g))))
    (fun x y => funext fun i => map_add _ _ _)
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    funext i
    change M 1 (x (i - χ 0)) = x i
    rw [map_one,map_zero,sub_zero]
    rfl
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    funext i
    change M (g*h) (x (i - χ (.ofMul g + .ofMul h))) =
      M g (M h (x (i - χ (.ofMul g) - χ (.ofMul h))))
    rw [map_mul,map_add,sub_add_eq_sub_sub]
    rfl

def data : LocalNorm.Data (GLoc q) A (I → A) where
  p := p.val
  L := M
  H := permute E p q χ
  i := AddMonoidHom.mk' (fun x _ => x) (fun _ _ => rfl)
  N := AddMonoidHom.mk' (fun y => ∑ i, y i) (fun x y =>
    by simp only [Pi.add_apply,Finset.sum_add_distrib])
  s := AddMonoidHom.mk' (fun y i => y (i+1)-y i)
    (by intro x y; funext i; simp only [Pi.add_apply]; abel)
  norm_diag x := by
    change ∑ _ : I, x = _
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  shift_diag x := funext fun _ => sub_self x
  norm_eqv g x := by
    change ∑ i, M g (x (i - χ (.ofMul g))) = M g (∑ i, x i)
    rw [← map_sum]
    exact congrArg (M g) (Equiv.sum_comp (Equiv.subRight _) x)
  shift_eqv g x := by
    funext i
    change M g (x (i+1 - χ (.ofMul g))) - M g (x (i - χ (.ofMul g))) =
      M g (x (i - χ (.ofMul g) + 1) - x (i - χ (.ofMul g)))
    rw [map_sub,sub_add_eq_add_sub]
  divide := (localData E p q).divide

def incl : U →+ LocalNorm.fixed M :=
  (rationalMap E q).codRestrict _ (fun x => (rational_iff E q _).mp ⟨x,rfl⟩)

def norms : AddSubgroup U :=
  (data E p q χ).norm.range.comap (incl E q)

lemma mem_norms (x : U) : x ∈ norms E p q χ ↔
    ∃ y : I → A, (∀ g i, M g (y (i - χ (.ofMul g))) = y i) ∧
      ∑ i, y i = jQ x := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y.val,fun g i => congrFun (y.property g) i,congrArg Subtype.val hy⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨⟨y,fun g => funext (hy g)⟩,Subtype.ext h⟩

def kappa : U →+ classesAt E p q :=
  (archiveEquiv (localRep E p q)).symm.toAddEquiv.toAddMonoidHom.comp
    (Local.Points.connecting (localData E p q))

lemma kappa_zero (x : U) : kappa E p q x = 0 ↔ ∃ y : U, p.val • y = x := by
  change (archiveEquiv (localRep E p q)).symm (Local.Points.connecting (localData E p q) x) = 0 ↔ _
  rw [map_eq_zero_iff _ (archiveEquiv (localRep E p q)).symm.injective,Local.Points.zero]

lemma kappa_range : (kappa E p q).range = (kummerSpace E p q).toAddSubgroup := by
  ext z
  change z ∈ _ ↔ z ∈ kummerSpace E p q
  rw [mem_kummerSpace,show localKummer E p q =
    (Local.Points.connecting (localData E p q)).range from
      (Local.Points.image (localData E p q)).symm]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,((archiveEquiv _).apply_symm_apply _).symm⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,(archiveEquiv _).symm_apply_eq.mpr hx⟩

lemma kappa_spec (x : U) :
    ∃ y : A, p.val • y = jQ x ∧ ∃ a : Z, π a = kappa E p q x ∧
      ∀ g, M g y - y = localEmbed E p q (a.val g) := by
  obtain ⟨y,hy,a,ha,h⟩ := Local.Points.spec (localData E p q) x
  exact ⟨y,hy,a,((archiveEquiv _).eq_symm_apply).mpr ha,h⟩

theorem test (x : U) : kappa E p q x ∈ space E p q χ ↔ x ∈ norms E p q χ := by
  obtain ⟨y,hy,a,ha,h⟩ := kappa_spec E p q x
  rw [← ha,principal,mem_norms]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨fun i => y-z.val i,?_,?_⟩
    · intro g i
      rw [map_sub]
      have e := (hz g i).trans (h g).symm
      rw [sub_eq_iff_eq_add.mp e]
      abel
    · rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        show ∑ i, z.val i = 0 from z.property,sub_zero,hy]
  · rintro ⟨w,hw,hs⟩
    have hm : ∑ i, (y-w i) = 0 := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hs,hy,sub_self]
    refine ⟨⟨fun i => y-w i,hm⟩,fun g i => ?_⟩
    change M g (y - w _) - (y - w i) = _
    rw [map_sub,hw,sub_sub_sub_cancel_right,h]

theorem archive_iff (x : U) : kappa E p q x ∈ space E p q χ ↔
    (data E p q χ).kummer (incl E q x) ∈ (data E p q χ).twist := by
  exact (test E p q χ x).trans ((data E p q χ).local_test (incl E q x)).symm

theorem intersection :
    (kummerSpace E p q ⊓ space E p q χ).toAddSubgroup =
      (norms E p q χ).map (kappa E p q) := by
  have h : norms E p q χ = (space E p q χ).toAddSubgroup.comap (kappa E p q) :=
    AddSubgroup.ext fun x => (test E p q χ x).symm
  rw [h,AddSubgroup.map_comap_eq,kappa_range]
  rfl

def defect : U →+ (classesAt E p q ⧸ space E p q χ) :=
  (space E p q χ).mkQ.toAddMonoidHom.comp (kappa E p q)

lemma defect_kernel : (defect E p q χ).ker = norms E p q χ :=
  AddSubgroup.ext fun x => (Submodule.Quotient.mk_eq_zero (space E p q χ)).trans (test E p q χ x)

def defectEquiv : (U ⧸ norms E p q χ) ≃+ (defect E p q χ).range :=
  (QuotientAddGroup.quotientAddEquivOfEq (defect_kernel E p q χ).symm).trans
    (QuotientAddGroup.quotientKerEquivRange _)

lemma exists_section (t : GLoc q) (ht : χ (.ofMul t) ≠ 0) :
    ∃ σ : I → GLoc q, (∀ i, χ (.ofMul (σ i)) = i) ∧
      (∀ i, ∃ n : ℕ, σ i = t^n) := by
  let n (i : I) := (ZMod.finEquiv p.val i * (coeff p q χ t)⁻¹).val
  refine ⟨fun i => t ^ n i,fun i => ?_, fun i => ⟨n i,rfl⟩⟩
  apply (ZMod.finEquiv p.val).injective
  change coeff p q χ (t ^ n i) = _
  rw [coeff_pow]
  unfold n
  rw [ZMod.natCast_zmod_val]
  exact inv_mul_cancel_right₀ (coeff_ne p q χ t ht) _

theorem trace (σ : I → GLoc q) (hs : ∀ i, χ (.ofMul (σ i)) = i) (x : U) :
    x ∈ norms E p q χ ↔
      ∃ y : A, (∀ g ∈ kernel p q χ, M g y = y) ∧ ∑ i, M (σ i) y = jQ x := by
  rw [mem_norms]
  constructor
  · rintro ⟨y,hy,h⟩
    refine ⟨y 0,fun g hg => ?_,?_⟩
    · have e := hy g 0
      rw [show χ (.ofMul g) = 0 from hg,sub_zero] at e
      exact e
    · have e (i : I) : M (σ i) (y 0) = y i := by
        simpa only [hs,sub_self] using hy (σ i) i
      simp only [e,h]
  · rintro ⟨y,hy,h⟩
    refine ⟨fun i => M (σ i) y,?_,h⟩
    intro g i
    let j := i - χ (.ofMul g)
    have hm : (σ i)⁻¹ * (g * σ j) ∈ kernel p q χ := by
      change χ (-Additive.ofMul (σ i) + (Additive.ofMul g + .ofMul (σ j))) = 0
      rw [map_add,map_neg,map_add,hs,hs]
      unfold j
      abel
    have e := congrArg (M (σ i)) (hy _ hm)
    change M (σ i) (M ((σ i)⁻¹ * (g * σ j)) y) = _ at e
    have eq (u v : GLoc q) (a : A) : M u (M v a) = M (u*v) a := by rw [map_mul]; rfl
    rw [eq,mul_inv_cancel_left,← eq] at e
    exact e

theorem good_unramified (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))
    (hne : q ≠ p) (good : Ramification.Good E q) (unr : ¬ Ramifies p q χ) :
    norms E p q χ = ⊤ := by
  apply top_unique
  intro x _
  rw [← test,Twist.good_unramified E p q χ lc hne good unr,
    ← kummer_eq_unramified E p q hne good]
  change kappa E p q x ∈ (kummerSpace E p q).toAddSubgroup
  rw [← kappa_range]
  exact ⟨x,rfl⟩


/-- For a ramified character at good reduction the full norm image is
p times the rational points. We use an inertial system of representatives
to divide the norm. Its p-torsion errors have equal reduction and hence
are equal, so they cancel in the sum. This includes p = 2. -/
theorem good_ramified (hne : q ≠ p) (good : Ramification.Good E q)
    (ram : Ramifies p q χ) :
    norms E p q χ = (nsmulAddMonoidHom (α := U) p.val).range := by
  obtain ⟨g₀,hg₀,ng₀⟩ := ram
  obtain ⟨σ,hs,hpow⟩ := exists_section p q χ g₀ ng₀
  have inert (i : I) : σ i ∈ inertia q := by
    obtain ⟨n,e⟩ := hpow i
    rw [e]
    exact (inertia q).pow_mem hg₀ n
  obtain ⟨W,hW,hgood⟩ := good
  obtain ⟨r,det,hi,_⟩ := local_reduction E hW
  have hq : ¬ q.val ∣ p.val := by simpa only [pow_one] using residue_characteristic p hne 1
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,he⟩ := (mem_norms E p q χ x).mp hx
    obtain ⟨a,ha⟩ := (localData E p q).divide (y 0)
    let z (i) := M (σ i) a
    have hz (i) : p.val • z i = y i := by
      have e := hy (σ i) i
      rw [hs,sub_self] at e
      unfold z
      rw [← map_nsmul,ha,e]
    have hm : (∑ i, z i) ∈ (rationalMap E q).range := by
      apply (rational_iff E q _).mpr
      intro g
      let t := χ (.ofMul g)
      let d (i : I) := M g (z (i-t)) - z i
      have hd (i : I) : p.val • d i = 0 := by
        unfold d
        rw [smul_sub,← map_nsmul,hz,hz,hy,sub_self]
      have hgr (i) : r (M g (z i)) = r (M g a) := by
        have hgi := (inferInstance : (inertia q).Normal).conj_mem _ (inert i) g
        have h := hi _ hgi (M g a)
        have eq (u v : GLoc q) (b : A) : M u (M v b) = M (u*v) b := by rw [map_mul]; rfl
        rw [eq,inv_mul_cancel_right,← eq] at h
        exact h
      have rd (i) : r (d i) = r (M g a) - r a := by
        unfold d
        rw [map_sub,hgr]
        exact congrArg (r (M g a) - ·) (hi _ (inert i) a)
      have hde (i) : d i = d 0 := by
        apply sub_eq_zero.mp
        apply det _ _ hq
        · rw [smul_sub,hd,hd,sub_self]
        · rw [map_sub,rd,rd,sub_self]
      have sum : ∑ i, d i = 0 := by
        simp only [hde,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hd]
      change ∑ i, (M g (z (i-t)) - z i) = 0 at sum
      rw [Finset.sum_sub_distrib,← map_sum,show ∑ i, z (i-t) = ∑ i, z i from
        Equiv.sum_comp (Equiv.subRight t) z,sub_eq_zero] at sum
      exact sum
    obtain ⟨b,hb⟩ := hm
    refine ⟨b,(localData E p q).inj ?_⟩
    change jQ (p.val • b) = jQ x
    rw [map_nsmul,hb,Finset.smul_sum]
    simpa only [hz] using he
  · rintro _ ⟨x,rfl⟩
    rw [← test]
    have h : kappa E p q (p.val • x) = 0 := (kappa_zero E p q _).mpr ⟨x,rfl⟩
    exact h.symm ▸ (space E p q χ).zero_mem

theorem transverse (hne : q ≠ p) (good : Ramification.Good E q)
    (ram : Ramifies p q χ) : Disjoint (kummerSpace E p q) (space E p q χ) := by
  apply Submodule.disjoint_def.mpr
  intro z h h'
  obtain ⟨x,rfl⟩ := (show z ∈ (kappa E p q).range from by rw [kappa_range]; exact h)
  rw [test,good_ramified E p q χ hne good ram] at h'
  exact (kappa_zero E p q x).mpr h'

theorem norm_index (hne : q ≠ p) (good : Ramification.Good E q)
    (ram : Ramifies p q χ) : Nat.card (U ⧸ norms E p q χ) =
      Nat.card (Representation.invariants (localRep E p q)) := by
  rw [good_ramified E p q χ hne good ram]
  have h := point_index_good E p q hne good
  rw [PointIndex,ite_eq_right (Ne.symm hne),one_mul] at h
  exact h.trans (Nat.card_congr (localFixed E p q))

end Norm
end Twist
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Norm.archive_iff
#print axioms ECPoints.PadicChart.Twist.Norm.intersection
#print axioms ECPoints.PadicChart.Twist.Norm.defectEquiv
#print axioms ECPoints.PadicChart.Twist.Norm.trace
#print axioms ECPoints.PadicChart.Twist.Norm.good_ramified
#print axioms ECPoints.PadicChart.Twist.Norm.transverse
#print axioms ECPoints.PadicChart.Twist.Norm.norm_index
