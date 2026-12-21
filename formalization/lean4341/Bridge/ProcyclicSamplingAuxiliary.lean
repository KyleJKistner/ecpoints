import Bridge.ProcyclicSamplingCompositum

/-!
# Auxiliary inertia and the exact side marginal

Surjectivity of ξ on one good inertia outside p and the radical support
suffices. No unramifiedness of the recorded cocycles at that prime is
assumed. The independent tuple is reset by commutators afterward.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {A B ι : Type*} [CommGroup A] [CommGroup B] (χ : GQ →* A)
local notation "L" => residual E p
local notation "V" => Leaf p


open Record.Kummer
variable (n : ℕ) (ξ : GQ →* B) (k : ℕ) (hk : k ≤ n+1) (T : Finset Nat.Primes)
    (q : Nat.Primes) (hne : q ≠ p) (hq : Ramification.Good E q) (ht : q ∉ T)
    (ontoξ : ∀ b : B, ∃ g ∈ inertia q, ξ (loc q g) = b)

include hne ht in
theorem radical_inertia (g : GLoc q) (hg : g ∈ inertia q) :
    loc q g ∈ (radicals p n k T).fixingSubgroup := by
  apply (fixing_radicals p n k T _).mpr
  constructor
  · rw [BaseGal,cut_fixing _ (level_lc p n),MonoidHom.mem_ker]
    exact level_unram p q n hne hg
  · intro i
    apply inertia_radical _ (Mode.root_pow p k i.val) q (other_ndvd hne.symm k) _ hg
    have h : i.val ≠ q := fun e => ht (e ▸ i.property)
    simpa using (other_ndvd h 1)

variable (j : BaseGal p n)

include hne hq ht ontoξ in
theorem auxiliary_lift (b : B) :
    ∃ u : BaseGal p n, pair E p n k T hk u = pair E p n k T hk j ∧ ξ u.val = b := by
  obtain ⟨g,hg,hb⟩ := ontoξ (b / ξ j.val)
  have hu := radical_inertia p n k T q hne ht g hg
  let v : BaseGal p n := ⟨loc q g,((fixing_radicals _ _ _ _ _).mp hu).1⟩
  have hl : labels p n k hk T v = 1 := by
    rw [← MonoidHom.mem_ker,labels_ker]; exact hu
  have he : special E p n v = 1 := by
    rw [← map_one (special E p n),special_iff]
    exact (residual_unram E p q hne hq hg).trans (map_one (L)).symm
  have hv : pair E p n k T hk v = 1 := Prod.ext he hl
  refine ⟨v*j,by rw [map_mul,hv,one_mul],?_⟩
  rw [Subgroup.coe_mul,map_mul,show ξ v.val = b / ξ j.val from hb,div_mul_cancel]

abbrev marginal : (level p n).ker →* (pair E p n k T hk).range × B :=
  ((pair E p n k T hk).rangeRestrict.prod (ξ.comp (BaseGal p n).subtype)).comp
    (toBase p n).toMonoidHom

abbrev attained := retained E p (level p n) (sides p n ξ k hk T)

theorem same_marginal (g h : (level p n).ker) :
    marginal E p n ξ k hk T g = marginal E p n ξ k hk T h ↔
      attained E p n ξ k hk T g = attained E p n ξ k hk T h := by
  let u := toBase p n g
  let v := toBase p n h
  change ((pair E p n k T hk).rangeRestrict u,ξ u.val) =
    ((pair E p n k T hk).rangeRestrict v,ξ v.val) ↔
    ((L).asGroupHom u.val,ξ u.val,labels p n k hk T u) =
    ((L).asGroupHom v.val,ξ v.val,labels p n k hk T v)
  rw [Prod.mk.injEq,Subtype.ext_iff,Prod.mk.injEq,Prod.mk.injEq,Units.ext_iff]
  change (special E p n u = special E p n v ∧
    labels p n k hk T u = labels p n k hk T v) ∧ _ ↔
    (L) u.val = (L) v.val ∧ _
  rw [Prod.mk.injEq,special_iff]
  tauto

include hne hq ht ontoξ in
theorem marginal_onto : Function.Surjective (marginal E p n ξ k hk T) := by
  rintro ⟨⟨_,j,rfl⟩,b⟩
  obtain ⟨u,hu,hb⟩ := auxiliary_lift E p n ξ k hk T q hne hq ht ontoξ j b
  obtain ⟨g,rfl⟩ := (toBase p n).surjective u
  exact ⟨g,Prod.ext (Subtype.ext hu) hb⟩


theorem same_kernel :
    (attained E p n ξ k hk T).ker = (marginal E p n ξ k hk T).ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← map_one (attained E p n ξ k hk T),
    ← map_one (marginal E p n ξ k hk T),same_marginal]

include hne hq ht ontoξ in
theorem auxiliary_equiv :
    ∃ e : (attained E p n ξ k hk T).range ≃* (pair E p n k T hk).range × B,
      ∀ g, e ((attained E p n ξ k hk T).rangeRestrict g) = marginal E p n ξ k hk T g := by
  let m := attained E p n ξ k hk T
  let a := QuotientGroup.quotientKerEquivRange m
  let b := QuotientGroup.liftEquiv _ (marginal_onto E p n ξ k hk T q hne hq ht ontoξ)
    (same_kernel E p n ξ k hk T)
  refine ⟨a.symm.trans b,fun g => ?_⟩
  have he : a (QuotientGroup.mk g) = m.rangeRestrict g := rfl
  rw [← he,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
  rfl

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.radical_inertia
#print axioms ECPoints.Curve.Sampling.auxiliary_lift
#print axioms ECPoints.Curve.Sampling.same_marginal
#print axioms ECPoints.Curve.Sampling.marginal_onto
#print axioms ECPoints.Curve.Sampling.auxiliary_equiv
