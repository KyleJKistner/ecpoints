import Bridge.CyclicTraces
import Bridge.Stability
import Bridge.CurveField

/-!
# Recovering the full point rank from cyclic quotient fields

The marked quotient may be any finite abelian group, with no
restriction on its exponent. The only finite generation hypothesis
is that of the top point group. Descent takes place in the given
absolute closure so the quotient fields are the actual intermediate
fields in the marked extension.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace ECPoints.CyclicRank
open SAV Function ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical
variable {G : Type} [CommGroup G] [Finite G]
  (A : AbVar ℚ) (φ : GQ →* G) (lc : IsLocallyConstant φ) (onto : Surjective φ)

abbrev subfield (H : Subgroup G) := IntermediateField.fixedField (H.comap φ)

omit [Finite G] in
lemma subfield_le (H : Subgroup G) : subfield φ H ≤ Record.cut φ := by
  apply IntermediateField.fixedField_antitone
  intro σ hσ
  change φ σ ∈ H
  rw [MonoidHom.mem_ker.mp hσ]
  exact H.one_mem

omit [Finite G] in
lemma points_descend (H : Subgroup G) (x : A.Point QB)
    (h : ∀ σ : GQ, φ σ ∈ H → A.map σ.toAlgHom x = x) :
    ∃ y : A.Point (subfield φ H), A.map (subfield φ H).val y = x := by
  refine spec_descent_of_fixed (X := A.sch) (subfield φ H).val
    (fun σ : H.comap φ => σ.val.toAlgHom) ?_ x (fun σ => h _ σ.property)
  intro a ha
  exact ⟨⟨a,(IntermediateField.mem_fixedField_iff (H.comap φ) a).mpr
    (fun g hg => ha ⟨g,hg⟩)⟩,rfl⟩

omit [Finite G] in
include lc onto in
lemma exists_point_action :
    ∃ ρ : G →* AddMonoid.End (A.Point (Record.cut φ)),
      ∀ (σ : GQ) x, A.map (Record.cut φ).val (ρ (φ σ) x) =
        A.map σ.toAlgHom (A.map (Record.cut φ).val x) := by
  let := (Record.cut_galois φ lc).2
  let r : GQ →* Gal((Record.cut φ)/ℚ) := AlgEquiv.restrictNormalHom (Record.cut φ)
  have hk : φ.ker ≤ r.ker := by
    rw [show r.ker = _ from (Record.cut φ).restrictNormalHom_ker,Record.cut_fixing φ lc]
  choose s hs using onto
  let σ := (φ.liftOfRightInverse s hs) ⟨r,hk⟩
  have hσ : σ.comp φ = r := MonoidHom.liftOfRightInverse_comp φ s hs ⟨r,hk⟩
  refine ⟨(Stability.action A ℚ (Record.cut φ)).comp σ,?_⟩
  intro g x
  rw [MonoidHom.comp_apply,← MonoidHom.comp_apply σ φ g,hσ]
  change A.map (Record.cut φ).val
    (A.map ((r g).restrictScalars ℚ).toAlgHom x) = _
  rw [← A.map_comp,← A.map_comp]
  apply congrArg (fun f => A.map f x)
  exact AlgHom.ext fun a => AlgEquiv.restrictNormal_commutes g (Record.cut φ) a

lemma multiple_nat {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ N] (f : M →+ N) (hf : Injective f)
    (hr : Module.rank ℤ N = Module.rank ℤ M) (x : N) :
    ∃ k : ℕ, 0 < k ∧ k • x ∈ f.range := by
  obtain ⟨n,hn,hm⟩ := Displacement.multiple f hf (congrArg Cardinal.toNat hr.symm) x
  refine ⟨n.natAbs,Int.natAbs_pos.mpr hn,?_⟩
  rcases Int.natAbs_eq n with h|h
  · rw [h,natCast_zsmul] at hm
    exact hm
  · rw [h,neg_smul,natCast_zsmul] at hm
    exact f.range.neg_mem_iff.mp hm

variable [Module.Finite ℤ (A.Point (Record.cut φ))]

omit [Finite G] in
lemma lift_multiple (H : Subgroup G) (x : A.Point (Record.cut φ))
    (h : ∀ σ : GQ, φ σ ∈ H →
      A.map σ.toAlgHom (A.map (Record.cut φ).val x) = A.map (Record.cut φ).val x)
    (hr : Module.rank ℤ (A.Point (subfield φ H)) = Module.rank ℤ (A.Point ℚ)) :
    ∃ k : ℕ, 0 < k ∧ k • x ∈ (Stability.up A ℚ (Record.cut φ)).range := by
  let F := subfield φ H
  let K := Record.cut φ
  let j := IntermediateField.inclusion (subfield_le φ H)
  have : Module.Finite ℤ (A.Point F) :=
    Module.Finite.of_injective (A.map j).toIntLinearMap (A.map_injective j)
  obtain ⟨y,hy⟩ := points_descend A φ H (A.map K.val x) h
  obtain ⟨k,hk,z,hz⟩ := multiple_nat (Stability.up A ℚ F) (A.map_injective _) hr y
  refine ⟨k,hk,z,A.map_injective K.val ?_⟩
  have hz' := congrArg (A.map F.val) hz
  rw [map_nsmul,hy] at hz'
  rw [map_nsmul,← hz']
  change A.map K.val (A.map (IsScalarTower.toAlgHom ℚ ℚ K) z) =
    A.map F.val (A.map (IsScalarTower.toAlgHom ℚ ℚ F) z)
  rw [← A.map_comp,← A.map_comp]
  rfl

include lc onto in
theorem top_rank
    (h : ∀ H : Subgroup G, IsCyclic (G ⧸ H) →
      Module.rank ℤ (A.Point (subfield φ H)) = Module.rank ℤ (A.Point ℚ)) :
    Module.rank ℤ (A.Point (Record.cut φ)) = Module.rank ℤ (A.Point ℚ) := by
  obtain ⟨ρ,hρ⟩ := exists_point_action A φ lc onto
  refine rank_from_cyclic ρ (Stability.up A ℚ (Record.cut φ)) (A.map_injective _)
    (fun H hc x hx => lift_multiple A φ H x ?_ (h H hc))
  intro σ hσ
  rw [← hρ,hx _ hσ]

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.exists_point_action
#print axioms ECPoints.CyclicRank.top_rank
