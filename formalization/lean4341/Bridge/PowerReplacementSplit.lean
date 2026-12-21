import Bridge.PowerReplacementOrientation
import Bridge.UnramifiedRecord
import Bridge.NorthMarkedFields

/-!
# Only complete splitting is needed at a width-two mark

The base field records the residual representation and the required
roots of unity. For good q away from p the two restrictions on q are
exactly complete splitting in that base field. The splitting condition
below is also expressed using residue degrees at all places over q.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField

namespace Split

def All (K : IntermediateField ℚ QB) (q : Nat.Primes) : Prop :=
  (∀ g ∈ inertia q, North.loc q g ∈ K.fixingSubgroup) ∧ Frob q ∈ K.fixingSubgroup

theorem residue (K : IntermediateField ℚ QB) [NumberField K] [IsGalois ℚ K]
    (q : Nat.Primes) :
    All K q ↔ Unram K q ∧ ∀ v : Seed.V K, v.p = q → v.f = 1 := by
  let a : Seed.Emb K := K.val.toRingHom
  have hd : a.den = K.fixingSubgroup := by
    ext g
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx => DFunLike.congr_fun h ⟨x,hx⟩,
      fun h => Seed.Emb.ext (fun x => h x.val x.property)⟩
  rw [All,← unram_iff_fix]
  refine and_congr_right fun hu => ?_
  have hg := (glass_iff_unram K q).mpr hu
  constructor
  · intro h v hv
    obtain ⟨b,rfl⟩ := Seed.send hv
    apply (hg.fixed b).mp
    obtain ⟨z,rfl⟩ := a.trans b
    change Frob q ∈ (z • a).den
    rw [Seed.Emb.den_smul,hd]
    have hN := (InfiniteGalois.normal_iff_isGalois K).mpr inferInstance
    simpa using hN.conj_mem _ h z⁻¹
  · intro h
    rw [← hd]
    exact (hg.fixed a).mpr (h _ (Seed.post_p q a))

theorem cut_iff {G : Type*} [Group G] (f : GQ →* G) (lc : IsLocallyConstant f)
    (q : Nat.Primes) (hu : ∀ g ∈ inertia q, f (North.loc q g) = 1) :
    All (cut f) q ↔ f (Frob q) = 1 := by
  rw [All,cut_fixing f lc]
  exact and_iff_right hu

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)
  (q : Nat.Primes)

abbrev lower := cut (joint E p (level p n))

theorem width_two_iff : width E p q = 2 ↔ residual E p (Frob q) = 1 := by
  have h : finrank (ZMod p) (Leaf p) = 2 := by
    change finrank (ZMod p) (Fin 2 → ZMod p) = _
    simp
  change finrank (ZMod p) (LinearMap.ker (residual E p (Frob q) - 1)) = 2 ↔ _
  conv_lhs => rhs; rw [← h]
  erw [← Submodule.eq_top_iff_finrank_eq,LinearMap.ker_eq_top,sub_eq_zero]

theorem lower_iff (ne : q ≠ p) (good : Ramification.Good E q) :
    All (lower E p n) q ↔ width E p q = 2 ∧ p.val^(n+1) ∣ q.val-1 := by
  rw [lower,cut_iff _ (joint_lc E p _ (level_lc p n)) q
    (fun _ hg => Prod.ext (Units.ext (residual_unram E p q ne good hg)) (level_unram p q n ne hg)),
    width_two_iff,← level_frob p n ne]
  exact ⟨fun h => ⟨congrArg Units.val (congrArg Prod.fst h),congrArg Prod.snd h⟩,
    fun h => Prod.ext (Units.ext h.1) h.2⟩

end Split
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Split.residue
#print axioms ECPoints.PowerLocal.Replacement.Split.lower_iff
