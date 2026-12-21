import Bridge.NorthMarked
import Bridge.NorthDensity
import Bridge.CurveImage

/-!
# Supply of silent primes for the geometric Kummer diagram

An odd irreducible residual representation has a silent element in
the derived subgroup. Apply topological Chebotarev to its joint image
with any locally constant abelian character. This also allows arbitrary
congruences q ≡ 1 mod m and finite exclusions, with m fixed first.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
local notation "r" => Curve.residual E p
local notation "V" => Leaf p

lemma fixed_of_conj (g a : North.GQ)
    (h : ∀ x : V, (r) (a⁻¹ * g * a) x = x → x = 0) :
    ∀ x : V, (r) g x = x → x = 0 := by
  intro x hx
  have e : (r) a⁻¹ x = 0 := by
    apply h
    rw [← Module.End.mul_apply,← map_mul,mul_assoc,mul_inv_cancel,mul_one,
      map_mul,Module.End.mul_apply,hx]
  have t := congrArg ((r) a) e
  rwa [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply,
    map_zero] at t

variable {B : Type*} [CommGroup B] (χ : North.GQ →* B) (lc : IsLocallyConstant χ)

include odd hi lc in
theorem frequently_quiet_abelian :
    ∃ᶠ q : Nat.Primes in cofinite, Quiet E p q ∧ χ (Frob q) = 1 := by
  obtain ⟨g,hd,hg⟩ := silent_derived E p odd hi
  have hχ := Selmer.Scalar.fixes_abelian hd χ
  have hh := frequently_frob (MonoidHom.prod (r) χ) ((residual_lc E p).prodMk lc) g
  apply (hh.and_eventually ((good_cofinite E).and (eventually_cofinite_ne p))).mono
  rintro q ⟨⟨a,ha⟩,good,hq⟩
  have hr : (r) (a⁻¹ * Frob q * a) = (r) g := congrArg Prod.fst ha
  have he : χ (a⁻¹ * Frob q * a) = 1 := (congrArg Prod.snd ha).trans hχ
  rw [map_mul,map_mul,map_inv,mul_comm (χ a)⁻¹,mul_assoc,inv_mul_cancel,mul_one] at he
  refine ⟨⟨hq,good,fixed_of_conj E p (Frob q) a ?_⟩,he⟩
  rw [hr]
  exact (residual_silent_iff E p g).mp hg

def residue (m : ℕ) : North.GQ →* (ZMod m)ˣ :=
  (modCyc m).comp absolute.toMulEquiv.toMonoidHom

lemma residue_lc (m : ℕ) : IsLocallyConstant (residue m) :=
  (isLocallyConstant_modCyc m).comp_continuous absolute.continuous

lemma residue_frob (m : ℕ) (q : Nat.Primes) (hm : ¬q.val ∣ m) :
    (residue m (Frob q)).val = q.val := by
  have hg : IsGeoFrob (North.frob q)⁻¹ q := by
    apply isGeoFrob_abs_iff.mpr
    erw [map_inv,(arithmetic_iff q _).mp (North.froben_frob q),ofAdd_neg]
  change (modCyc m (absolute (North.loc q (North.frob q)))).val = _
  rw [absolute_loc]
  have h := hg.modCyc_inv (point q) hm
  erw [inv_inv] at h
  exact h

lemma eventually_away (m : ℕ) (hm : 0 < m) :
    ∀ᶠ q : Nat.Primes in cofinite, ¬q.val ∣ m := by
  have hf : {q : Nat.Primes | q.val ≤ m}.Finite :=
    (Set.finite_Iic m).preimage (f := fun q : Nat.Primes => q.val)
      (fun _ _ _ _ e => Subtype.ext e)
  exact (hf.subset (by
    intro q hq
    exact Nat.le_of_dvd hm (not_not.mp hq)))

include odd hi lc in
theorem frequently_quiet_mod (m : ℕ) (hm : 0 < m) :
    ∃ᶠ q : Nat.Primes in cofinite, Quiet E p q ∧ χ (Frob q) = 1 ∧ q.val ≡ 1 [MOD m] := by
  have h := frequently_quiet_abelian E p odd hi (χ.prod (residue m)) (lc.prodMk (residue_lc m))
  apply (h.and_eventually (eventually_away m hm)).mono
  rintro q ⟨⟨hq,hχ⟩,hqm⟩
  refine ⟨hq,congrArg Prod.fst hχ,?_⟩
  have hr : residue m (Frob q) = 1 := congrArg Prod.snd hχ
  rw [← ZMod.natCast_eq_natCast_iff,← residue_frob m q hqm,hr,Units.val_one,Nat.cast_one]

include odd hi in
theorem frequently_quiet :
    ∃ᶠ q : Nat.Primes in cofinite, Quiet E p q :=
  (frequently_quiet_abelian E p odd hi (residue 1) (residue_lc _)).mono (fun _ h => h.1)

variable {t : Set Nat.Primes} (ht : t.Finite) (m : ℕ) (hm : 0 < m)

include odd hi lc ht hm in
theorem quiet_family (n : ℕ) :
    ∃ W : Finset Nat.Primes, W.card = n ∧
      ∀ q ∈ W, q ∉ t ∧ Quiet E p q ∧ χ (Frob q) = 1 ∧ q.val ≡ 1 [MOD m] := by
  have h : ∀ᶠ q : Nat.Primes in cofinite, q ∉ t :=
    show (tᶜᶜ).Finite by simpa only [compl_compl] using ht
  have hq := (frequently_quiet_mod E p odd hi χ lc m hm).and_eventually h
  obtain ⟨W,hw,hn⟩ := (frequently_cofinite_iff_infinite.mp hq).exists_subset_card_eq n
  exact ⟨W,hn,fun q h => ⟨(hw h).2,(hw h).1⟩⟩

def markedSet {s : Set Nat.Primes} (M : Prime.Marks s) : Set Nat.Primes :=
  {M.q₀.val,M.q₁.val}

include odd hi lc ht hm in
theorem append_marks :
    ∃ s : Set Nat.Primes, s.Finite ∧ t ⊆ s ∧
      ∃ M : Prime.Marks s, s = t ∪ markedSet M ∧
        ∀ q ∈ markedSet M, q ∉ t ∧ Quiet E p q ∧ χ (Frob q) = 1 ∧ q.val ≡ 1 [MOD m] := by
  obtain ⟨W,hn,hw⟩ := quiet_family E p odd hi χ lc ht m hm 2
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hn
  let s := t ∪ ({a,b} : Set Nat.Primes)
  let M : Prime.Marks s := ⟨⟨a,Or.inr (by simp)⟩,⟨b,Or.inr (by simp)⟩,
    fun h => hab (congrArg Subtype.val h)⟩
  refine ⟨s,ht.union ((Set.finite_singleton b).insert a),Set.subset_union_left,M,rfl,?_⟩
  intro q hq
  exact hw q (by simpa only [Finset.mem_insert,Finset.mem_singleton] using
    (show q = a ∨ q = b from hq))

include odd hi ht hm in
theorem append_quiet :
    ∃ s : Set Nat.Primes, s.Finite ∧ t ⊆ s ∧
      ∃ M : Prime.Marks s, s = t ∪ markedSet M ∧
        ∀ q ∈ markedSet M, q ∉ t ∧ Quiet E p q ∧ q.val ≡ 1 [MOD m] := by
  obtain ⟨s,hs,hsub,M,e,hq⟩ :=
    append_marks E p odd hi (residue 1) (residue_lc _) ht m hm
  exact ⟨s,hs,hsub,M,e,fun q h => ⟨(hq q h).1,(hq q h).2.1,(hq q h).2.2.2⟩⟩

end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.frequently_quiet_mod
#print axioms ECPoints.Global.NorthBridge.quiet_family
#print axioms ECPoints.Global.NorthBridge.append_marks
#print axioms ECPoints.Global.NorthBridge.append_quiet
