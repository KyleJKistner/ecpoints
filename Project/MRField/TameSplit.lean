import MRField.TameRoot

/-! # Every active tame letter lifts to a degree-one place in its cyclotomic field -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical
namespace Auxiliary
open Local Place Finset IntermediateField Frobenius Ray Primes
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n m : ℕ} [NeZero n] [NeZero m] {r : Nat.Primes}

open CFT.Kummer
theorem fixes_letter {v : FinPlace K} (ht : ¬ v.resPrime.val ∣ m)
    (w : Letter m v) (hw : orderOf w.val.val = n)
    (ι : qbar →+* Qpbar r) (he : finPlace K ι = v) :
    decompAt K ι ≤ fixes n ({1} : Finset Kˣ) := by
  subst v
  obtain ⟨z,hz⟩ := local_root ht w hw
  have hζ := hz.map_of_injective (localMap K ι).injective
  rintro _ ⟨g,rfl⟩ x hx
  obtain ⟨t,ht',hp⟩ := root_iff.mp hx
  rw [mem_singleton.mp ht',Units.val_one,map_one] at hp
  apply ι.injective
  change ι (resQ ι g.val x) = _
  rw [resQ_apply]
  exact Kummer.fixed_pow_one hζ g.val.toRingHom (fix_localMap ι z g.prop)
    (y := ι x) (by rw [← map_pow,hp,map_one])

theorem splits_letter (h : K ≤ M) (hm : GKrel K M = fixes n ({1} : Finset Kˣ))
    {v : FinPlace K} (hv : v.f = 1) (ht : ¬ v.resPrime.val ∣ m)
    (w : Letter m v) (hw : orderOf w.val.val = n) : aboveOne (inc h) v := by
  let ι := pointAt v
  have he : finPlace K ι = v := finPlace_pointAt _
  obtain ⟨σ,hσ⟩ := exists_geoFrobK K ι
  have hg : σ ∈ GKrel K M := by
    rw [hm]
    apply fixes_letter ht w hw ι he
    obtain ⟨g,_,rfl⟩ := (isGeoFrobK_iff ..).mp hσ
    exact ⟨g,rfl⟩
  refine ⟨finPlace M ι,(comap_finPlace ι h).trans he,?_⟩
  rw [← resDeg_eq_f,hσ.resDeg_eq h hg,resDeg_eq_f,he,hv]

variable {h : K ≤ L}
theorem subcyclo (s : Setup h m) (hd : n ∣ m) :
    GKrel K L ≤ fixes n ({1} : Finset Kˣ) := by
  intro g hg x hx
  obtain ⟨t,ht',hp⟩ := root_iff.mp hx
  rw [mem_singleton.mp ht',Units.val_one,map_one] at hp
  have hζ := s.primitive.map_of_injective (inclQbar L).injective
  have h₀ : g.val (inclQbar L s.ζ) = inclQbar L s.ζ :=
    apply_inclQbar L (⟨g.val,hg⟩ : GK L) _
  exact Kummer.fixed_pow_one hζ g.val.toRingHom h₀ (y := x) (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hp).trans hd))

theorem cyclo_layer (s : Setup h m) (hd : n ∣ m) :
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (_ : K ≤ M),
      M ≤ L ∧ (GKrel K M).Normal ∧ GKrel K M = fixes n ({1} : Finset Kˣ) ∧
      ∃ ζ : M, IsPrimitiveRoot ζ n := by
  obtain ⟨M,hM,hk,he⟩ := exists_GKrel_eq (fixes n ({1} : Finset Kˣ)) open_fixes
  refine ⟨M,hM,hk,(GKrel_le_iff h).mp (by rw [he]; exact subcyclo s hd),
    by rw [he]; infer_instance, he,contains_primitive hk he.le (mem_singleton_self _)⟩

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.splits_letter
#print axioms MRField.Auxiliary.cyclo_layer
