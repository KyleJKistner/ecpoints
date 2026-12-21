import Bridge.Stability
import Bridge.CurveRank

/-!
# Simultaneous stability throughout a Galois p-tower

Use the actual Weierstrass point map and number fields in SAV.
At the top field it suffices to preserve rank and torsion when
the base has no p-torsion. Every intermediate field then preserves
all points and every prime's Selmer corank. Sha is finite.
The frequency of the two top-field hypotheses is a separate question.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
namespace ECPoints.Curve
open SAV Module Stability Displacement
open OAI.NumberTheory.RankCircuits.XL.Reef

variable {k : Type} [Field k] [NumberField k]
  (E : WeierstrassCurve k) [E.IsElliptic]
  (K L : Type) [Field K] [Algebra k K] [NumberField K]
  [Field L] [Algebra k L] [NumberField L]
  [Algebra K L] [IsScalarTower k K L]

omit [NumberField k] [NumberField K] [NumberField L] in
def extension : basePoints E K →+ basePoints E L :=
  Pt.map (IsScalarTower.toAlgHom k K L).toRingHom
    (congrArg E.map (IsScalarTower.toAlgHom k K L).comp_algebraMap)

omit [NumberField k] [NumberField K] [NumberField L] in
theorem old_iff :
    Old (up (variety E) K L) ↔ Old (extension E K L) := by
  have h (x : (variety E).Point K) :
      points E L (up (variety E) K L x) = extension E K L (points E K x) :=
    points_map E (IsScalarTower.toAlgHom k K L) x
  constructor
  · intro hS y hy
    obtain ⟨y,rfl⟩ := (points E L).surjective y
    obtain ⟨n,hn,hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
    have ht := (points E L).injective
      ((map_nsmul (points E L) n y).trans (hny.trans (map_zero _).symm))
    obtain ⟨x,rfl⟩ := hS y (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,ht⟩)
    exact ⟨points E K x,(h x).symm⟩
  · intro hC y hy
    obtain ⟨n,hn,hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
    have ht : IsOfFinAddOrder (points E L y) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨n,hn,by rw [← map_nsmul,hny,map_zero]⟩
    obtain ⟨x,hx⟩ := hC _ ht
    obtain ⟨x,rfl⟩ := (points E K).surjective x
    exact ⟨x,(points E L).injective ((h x).trans hx)⟩

omit [NumberField K] in
theorem stable_iff [IsGalois K L] {p : ℕ} (hG : IsPGroup p Gal(L/K))
    (hp : ∀ x : basePoints E K, p • x = 0 → x = 0) :
    Function.Surjective (extension E K L) ↔ rank E K = rank E L ∧ Old (extension E K L) := by
  let : MW := SAV.mordellWeil
  have := MW.fg (variety E) L
  have ht (x : (variety E).Point K) (hx : p • x = 0) : x = 0 := by
    apply (points E K).injective
    rw [map_zero]
    apply hp
    rw [← map_nsmul,hx,map_zero]
  have h := p_group_iff (variety E) K L hG ht
  rw [old_iff,points_finrank,points_finrank] at h
  exact (points_onto_iff E (IsScalarTower.toAlgHom k K L)).symm.trans h

def Stable : Prop :=
  Function.Surjective (extension E K L) ∧ rank E K = rank E L ∧
    Finite ((variety E).Sha L) ∧
    ∀ (q : ℕ) [Fact q.Prime],
      Selmer.corank q ((variety E).SelInf K q) = Selmer.corank q ((variety E).SelInf L q)

theorem stable_of_onto (h : Function.Surjective (up (variety E) K L)) : Stable E K L := by
  let e := AddEquiv.ofBijective (up (variety E) K L) ⟨(variety E).map_injective _,h⟩
  have hr := e.toIntLinearEquiv.finrank_eq
  rw [points_finrank,points_finrank] at hr
  refine ⟨(points_onto_iff E (IsScalarTower.toAlgHom k K L)).mp h, hr, finite_sha E L,?_⟩
  intro q _
  rw [corank_eq,corank_eq]
  exact (points_rank E).symm.trans (e.toIntLinearEquiv.rank_eq.trans (points_rank E))

theorem simultaneous [IsGalois K L] {p : ℕ} (hG : IsPGroup p Gal(L/K))
    (hp : ∀ x : basePoints E K, p • x = 0 → x = 0)
    (hr : rank E K = rank E L) (ht : Old (extension E K L)) :
    Stable E K L ∧ ∀ F : IntermediateField K L, Stable E K F := by
  have h := (points_onto_iff E (IsScalarTower.toAlgHom k K L)).mpr
    ((stable_iff E K L hG hp).mpr ⟨hr,ht⟩)
  exact ⟨stable_of_onto E K L h,
    fun F => stable_of_onto E K F (intermediate (variety E) K L h F)⟩

/-- A single finite-level witness gives an upper bound. Finiteness of Sha
ensures there is such a witness whenever the bound is true. -/
theorem rank_le_iff (q : ℕ) [hq : Fact q.Prime] (r : ℕ) :
    rank E L ≤ r ↔ ∃ j, Count.step (variety E) L q j < q^(r+1) := by
  let : MW := SAV.mordellWeil
  let : ShaFinite := SAV.afterBaseChange
  have := MW.fg (variety E) L
  have := ShaFinite.finite (variety E) L
  have he : Count.rk (variety E) L = rank E L := points_finrank E
  constructor
  · intro h
    refine ⟨Count.cap (variety E) L,?_⟩
    rw [Count.stable_after _ _ _ _ le_rfl, he, pow_lt_pow_iff_right₀ hq.out.one_lt]
    exact Nat.lt_succ_of_le h
  · rintro ⟨j,h⟩
    have ht := (Count.floor_step (variety E) L q j).trans_lt h
    rw [he, pow_lt_pow_iff_right₀ hq.out.one_lt] at ht
    exact Nat.le_of_lt_succ ht

omit [NumberField K] in
theorem rank_mono : rank E K ≤ rank E L := by
  have := finite_generation E L
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (extension E K L).toIntLinearMap) (Pt.map_injective _ _)

theorem finite_witness [IsGalois K L] {p : ℕ} (hG : IsPGroup p Gal(L/K))
    (hp : ∀ x : basePoints E K, p • x = 0 → x = 0)
    (q : ℕ) [Fact q.Prime] :
    (Stable E K L ∧ ∀ F : IntermediateField K L, Stable E K F) ↔
      Old (extension E K L) ∧ ∃ j, Count.step (variety E) L q j < q^(rank E K+1) := by
  rw [← rank_le_iff]
  constructor
  · rintro ⟨h,_⟩
    exact ⟨((stable_iff E K L hG hp).mp h.1).2,h.2.1.ge⟩
  · rintro ⟨ht,hr⟩
    exact simultaneous E K L hG hp (le_antisymm (rank_mono E K L) hr) ht

end ECPoints.Curve
#print axioms ECPoints.Curve.stable_iff
#print axioms ECPoints.Curve.simultaneous
#print axioms ECPoints.Curve.rank_le_iff
#print axioms ECPoints.Curve.finite_witness
