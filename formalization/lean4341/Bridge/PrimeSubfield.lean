import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow
import Mathlib.FieldTheory.Galois.Basic

/-!
# A cyclic subextension inside any nontrivial part of a Galois p-extension

The intermediate field need not be normal. Use an index-p subgroup
above the stabilizer, which is automatically normal in a finite p-group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ECPoints.PrimeSubfield
open IntermediateField Module

variable {p : ℕ} [hp : Fact p.Prime]

theorem maximal {G : Type} [Group G] [Finite G] (hG : IsPGroup p G)
    {H : Subgroup G} (h : H ≠ ⊤) :
    ∃ N : Subgroup G, H ≤ N ∧ N.index = p ∧ N.Normal := by
  obtain ⟨a,ha⟩ := hG.exists_card_eq
  obtain ⟨b,hb⟩ := (hG.to_subgroup H).exists_card_eq
  have hlt := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr h)
  rw [Subgroup.card_top,ha,hb,pow_lt_pow_iff_right₀ hp.out.one_lt] at hlt
  have hpow : p^(a-1) ∣ Nat.card G := ha.symm ▸ pow_dvd_pow p (Nat.sub_le a 1)
  obtain ⟨N,hN,hsub⟩ := Sylow.exists_subgroup_card_pow_prime_le p hpow H hb (by omega)
  have hi : N.index = p := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := N))
    rw [N.index_mul_card,ha,hN,← pow_succ',Nat.sub_add_cancel (by omega)]
  refine ⟨N,hsub,hi,Subgroup.normal_of_index_eq_minFac_card ?_⟩
  have hna : Nat.card G ≠ 1 := by
    rw [ha]
    exact (one_lt_pow₀ hp.out.one_lt (by omega : a ≠ 0)).ne'
  have hq := Nat.minFac_prime hna
  have hd : (Nat.card G).minFac ∣ p :=
    hq.dvd_of_dvd_pow (show _ ∣ p^a by rw [← ha]; exact Nat.minFac_dvd _)
  exact hi.trans ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp hd).symm

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def Cyclic (p : ℕ) (D : IntermediateField k L) : Prop :=
  finrank k D = p ∧ IsGalois k D ∧ IsCyclic Gal(D/k)

theorem inside [IsGalois k L] [FiniteDimensional k L] (hG : IsPGroup p Gal(L/k))
    {B : IntermediateField k L} (hne : B ≠ ⊥) :
    ∃ D : IntermediateField k L, D ≤ B ∧ Cyclic p D := by
  have h : B.fixingSubgroup ≠ ⊤ := by
    intro he
    apply hne
    rw [← IsGalois.fixedField_fixingSubgroup B, he, IsGalois.fixedField_top]
  obtain ⟨N,hsub,hn,hnorm⟩ := maximal hG h
  have hd : finrank k (fixedField N) = p := by
    rw [finrank_eq_fixingSubgroup_index L,fixingSubgroup_fixedField,hn]
  refine ⟨fixedField N,?_,hd,inferInstance,?_⟩
  · exact (fixedField_le hsub).trans_eq (IsGalois.fixedField_fixingSubgroup B)
  · exact isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank k _).trans hd)

theorem ambient {F B : IntermediateField k L} [IsGalois k F]
    [FiniteDimensional k F] (hG : IsPGroup p Gal(F/k)) (hne : B ≠ ⊥) (h : B ≤ F) :
    ∃ D : IntermediateField k L, D ≤ B ∧ Cyclic p D := by
  have hn : restrict h ≠ ⊥ := by
    intro he
    apply hne
    rw [← lift_restrict h,he,lift_bot]
  obtain ⟨U,hU,hc⟩ := inside hG hn
  have hle : lift U ≤ B := by
    rintro _ ⟨x,hx,rfl⟩
    exact (mem_restrict h x).mp (hU hx)
  let e := liftAlgEquiv U
  have hd : finrank k (lift U) = p := e.toLinearEquiv.finrank_eq.symm.trans hc.1
  have := Module.Finite.equiv e.toLinearEquiv
  have := hc.2.1
  have hg : IsGalois k (lift U) := IsGalois.of_algEquiv e
  exact ⟨_,hle,hd,hg,isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank k _).trans hd)⟩

/-- Choose at most one test per field. The choice precedes the varying extension. -/
theorem tests (p : ℕ) [Fact p.Prime] {S : Set (IntermediateField k L)} (hS : S.Finite)
    (hne : ∀ B ∈ S, B ≠ ⊥) :
    ∃ T : Set (IntermediateField k L), T.Finite ∧ (∀ D ∈ T, Cyclic p D) ∧
      ∀ F : IntermediateField k L, IsGalois k F → FiniteDimensional k F →
        IsPGroup p Gal(F/k) → (∀ D ∈ T, ¬D ≤ F) → ∀ B ∈ S, ¬B ≤ F := by
  classical
  let good (B : IntermediateField k L) := ∃ D, D ≤ B ∧ Cyclic p D
  let U := {B ∈ S | good B}
  let t (B : IntermediateField k L) := if e : good B then e.choose else ⊥
  have ht (B) (e : good B) : t B ≤ B ∧ Cyclic p (t B) := by
    rw [show t B = e.choose from dite_eq_left e]
    exact e.choose_spec
  refine ⟨t '' U,(hS.subset (fun _ h => h.1 : U ⊆ S)).image _,?_,?_⟩
  · rintro _ ⟨B,hB,rfl⟩
    exact (ht B hB.2).2
  · intro F _ _ hG ha B hB hle
    have hg := ambient hG (hne B hB) hle
    exact ha _ ⟨B,⟨hB,hg⟩,rfl⟩ ((ht B hg).1.trans hle)

end ECPoints.PrimeSubfield

#print axioms ECPoints.PrimeSubfield.tests
