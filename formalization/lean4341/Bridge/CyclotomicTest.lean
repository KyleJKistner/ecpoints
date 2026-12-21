import Bridge.CyclicAbsolute

/-!
# A uniform finite cyclotomic layer with nontrivial local p-quotients

At the prime p use a local inertia element of cyclotomic value 1+p.
At a different prime use inverse geometric Frobenius, with cyclotomic
value that prime. A common power lands in GK F, by the normal core.
Raising once more to p-1 removes the prime-to-p part. A sufficiently
large modulus keeps that value distinct from 1 at all retained places.
No cyclicity classification of groups of units is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Procyclic LocalCyclic Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization
open Filter Topology Function
open scoped Classical
variable {F : IntermediateField ℚ ℂ} [NumberField F] {p : ℕ} [Fact p.Prime]
  {S : Set (FinPlace F)}
local notation "k" => ZMod p

section Character

variable {G A : Type} [Group G] [CommGroup A] (f : G →* A)

lemma additive_probe {V : Type} [AddCommGroup V] (h : ∀ v : V, p • v = 0)
    {v : V} (hv : v ≠ 0) : ∃ a : V →+ k, a v ≠ 0 := by
  suffices aux : ∀ [Module k V], ∃ a : V →+ k, a v ≠ 0 from
    @aux (AddCommGroup.zmodModule h)
  intro modp
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_ne_zero k hv
  exact ⟨L.toAddMonoidHom,hL⟩

lemma character_of_elementary (hf : f ≠ 1) (he : ∀ g, f g ^ p = 1) :
    ∃ d : G →* Multiplicative k, d ≠ 1 ∧ f.ker ≤ d.ker := by
  have hp : ∀ a : Additive f.range, p • a = 0 := by
    intro a
    apply Additive.toMul.injective
    apply Subtype.ext
    change a.toMul.val ^ p = 1
    obtain ⟨g,hg⟩ := a.toMul.property
    rw [← hg,he]
  obtain ⟨g,hg⟩ := not_forall.mp (mt MonoidHom.ext_iff.mpr hf)
  have h : Additive.ofMul (f.rangeRestrict g) ≠ 0 :=
    fun ha => hg (congrArg (fun x : Additive f.range => x.toMul.val) ha)
  obtain ⟨L,hL⟩ := additive_probe hp h
  let χ := AddMonoidHom.toMultiplicativeRight L
  refine ⟨χ.comp f.rangeRestrict,fun e => hL ?_,?_⟩
  · exact congrArg Multiplicative.toAdd (DFunLike.congr_fun e g)
  · intro g' hg'
    exact (χ.comp f.rangeRestrict).mem_ker.mpr
      ((congrArg χ (show f.rangeRestrict g' = 1 from Subtype.ext hg')).trans (map_one χ))

lemma character_of_power {n : ℕ} (hf : f ≠ 1) (he : ∀ g, f g ^ (p^n) = 1) :
    ∃ d : G →* Multiplicative k, d ≠ 1 ∧ f.ker ≤ d.ker := by
  induction n generalizing f with
  | zero =>
    exact (hf (MonoidHom.ext fun g => by simpa using he g)).elim
  | succ n ih =>
    by_cases e : f ^ p = 1
    · exact character_of_elementary f hf (fun g => DFunLike.congr_fun e g)
    · have h (g : G) : (f ^ p) g ^ (p^n) = 1 := by
        rw [MonoidHom.pow_apply,← pow_mul,← pow_succ',he]
      obtain ⟨d,hd,kd⟩ := ih _ e h
      refine ⟨d,hd,le_trans ?_ kd⟩
      intro g hg
      rw [MonoidHom.mem_ker,MonoidHom.pow_apply,show f g = 1 from hg,one_pow]

lemma lc_of_ker_le [TopologicalSpace G] [TopologicalSpace A] [DiscreteTopology A]
    {D : Type} [Group D] {d : G →* D} (h : f.ker ≤ d.ker) (hc : Continuous f) :
    LC₁ (𝓝) d := by
  intro g
  filter_upwards [hc.continuousAt (x := g) (isOpen_discrete {f g} |>.mem_nhds rfl)] with i hi
  have hfg : f i = f g := hi
  have hk : i / g ∈ f.ker := by rw [MonoidHom.mem_ker,map_div,hfg,div_self']
  exact div_eq_one.mp ((map_div d i g).symm.trans (d.mem_ker.mp (h hk)))

end Character

section Tests
variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)

def sample (p ℓ : ℕ) : ℕ := if ℓ = p then p + 1 else ℓ

lemma sample_gt : 1 < sample p ℓ := by
  unfold sample
  split
  · exact Nat.succ_lt_succ (Fact.out : p.Prime).pos
  · exact (Fact.out : ℓ.Prime).one_lt

variable (p) in
lemma sample_local (n : ℕ) :
    ∃ g : GQp ℓ, (modCyc (p^n) (resQ ι g)).val = (sample p ℓ : ZMod (p^n)) := by
  by_cases h : ℓ = p
  · subst ℓ
    have hcop : (p + 1).Coprime (p^n) :=
      Nat.Coprime.pow_right n (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _))
    obtain ⟨g,_,e⟩ := modCyc_inertia_surjective ι n (ZMod.unitOfCoprime (p+1) hcop)
    exact ⟨g,by rw [e,ZMod.coe_unitOfCoprime,sample,ite_eq_left rfl]⟩
  · obtain ⟨g,hg⟩ := exists_geoFrob ℓ
    have hn : ¬ ℓ ∣ p^n := fun he => h
      ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
        ((Fact.out : ℓ.Prime).dvd_of_dvd_pow he))
    exact ⟨g⁻¹,by rw [sample,ite_eq_right h]; exact hg.modCyc_inv ι hn⟩

def sampleBound (F : IntermediateField ℚ ℂ) (p ℓ : ℕ) : ℕ :=
  (sample p ℓ)^((GK F).normalCore.index * (p - 1))

variable (F p) in
lemma bound_gt : 1 < sampleBound F p ℓ :=
  Nat.one_lt_pow (mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero)
    (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)) sample_gt

variable (F p) in
def test (n : ℕ) : localGal F ι →* (ZMod (p^(n+1)))ˣ :=
  (modCyc (p^(n+1))).comp ((resQ ι).comp (localGal F ι).subtype)

variable (F p) in
omit [NumberField F] [Fact p.Prime] in
lemma test_continuous (n : ℕ) : Continuous (test F p ι n) :=
  (continuous_modCyc _).comp ((continuous_resQ ι).comp continuous_subtype_val)

lemma test_ne {n : ℕ} (hn : sampleBound F p ℓ < p^(n+1)) :
    (test F p ι n)^(p-1) ≠ 1 := by
  obtain ⟨g,hg⟩ := sample_local p ι (n+1)
  let m := (GK F).normalCore.index
  have h : g^m ∈ localGal F ι := by
    rw [mem_localGal,map_pow]
    exact (GK F).normalCore_le ((GK F).normalCore.pow_index_mem _)
  intro he
  have H := congrArg Units.val (DFunLike.congr_fun he ⟨_,h⟩)
  change (modCyc (p^(n+1)) (resQ ι (g^m)) ^ (p-1)).val = 1 at H
  rw [map_pow,map_pow,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,hg,← pow_mul,
    ← Nat.cast_pow] at H
  have : Fact (1 < p^(n+1)) := ⟨(bound_gt F p (ℓ := ℓ)).trans hn⟩
  have e := congrArg ZMod.val H
  change ((sampleBound F p ℓ : ZMod (p^(n+1)))).val = ZMod.val (1 : ZMod (p^(n+1))) at e
  rw [ZMod.val_natCast_of_lt hn,ZMod.val_one] at e
  exact (bound_gt F p (ℓ := ℓ)).ne' e

lemma local_test {n : ℕ} (hn : sampleBound F p ℓ < p^(n+1)) :
    ∃ d : localGal F ι →* Multiplicative k,
      LC₁ (𝓝) d ∧ d ≠ 1 ∧ (test F p ι n).ker ≤ d.ker := by
  let f := test F p ι n
  have h (g : localGal F ι) : (f^(p-1)) g ^ (p^n) = 1 := by
    rw [MonoidHom.pow_apply,← pow_mul,mul_comm,← Nat.totient_prime_pow_succ Fact.out,
      ← ZMod.card_units_eq_totient]
    exact pow_card_eq_one
  obtain ⟨d,hd,hk⟩ := character_of_power _ (test_ne ι hn) h
  have he : f.ker ≤ d.ker := by
    refine le_trans ?_ hk
    intro g hg
    rw [MonoidHom.mem_ker,MonoidHom.pow_apply,show f g = 1 from hg,one_pow]
  exact ⟨d,lc_of_ker_le f he (test_continuous F p ι n),hd,he⟩

end Tests

variable (p) in
lemma uniform_layer (hs : S.Finite) :
    ∃ n : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ),
      finPlace F ι ∈ S → sampleBound F p ℓ < p^(n+1) := by
  obtain ⟨m,hm⟩ := (hs.image (fun v => sampleBound F p v.resPrime.val)).bddAbove
  refine ⟨m,fun ℓ _ ι hv => ?_⟩
  have h := hm (Set.mem_image_of_mem _ hv)
  rw [resPrime_finPlace] at h
  exact lt_of_le_of_lt h ((Nat.lt_two_pow_self (n := m)).trans_le
    ((Nat.pow_le_pow_left (Fact.out : p.Prime).two_le m).trans
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_succ m))))

end ECPoints.Global.Cyclic
#print axioms ECPoints.Global.Cyclic.uniform_layer
#print axioms ECPoints.Global.Cyclic.local_test
