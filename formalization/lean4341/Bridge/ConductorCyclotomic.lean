import Bridge.ConductorSpace
import Bridge.ConductorMarking
import OAI.NumberTheory.RankCircuits.XL.North.Eddy
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic

/-!
# Cyclotomic Galois Quotients, Local Inertia, and Wild Conductor Bounds

Builds the exact bridge between `Statement.cyclotomicSubfield f`, `North.inertia q`,
and finite unit-group products `CyclMod f := ∀ q : f.primeFactors, (ZMod (q^v_q(f)))ˣ`:

1. `cyclModMap f : GQ →* CyclMod f`: continuous and surjective (`cyclModMap_continuous`,
   `cyclModMap_surjective`), with exact kernel `(cyclotomicSubfield f).fixingSubgroup`
   (`ker_cyclModMap_eq_fixingSubgroup`).
2. `cyclModProj d f : CyclMod f →* CyclMod d` (`0 < d`, `d ∣ f`) compatible with `cyclModMap`.
3. **Exact inertia image (`inertiaImage_of_cyclMod`):** for any `φ : MarkedExt G` factoring as
   `ψ ∘ cyclModMap f`, `Marked.inertiaImage (galEquiv φ) q` is `⊥` for `q ∤ f`, and equals the
   range of the `q`-coordinate component `ψ_q : (ZMod (q^v_q(f)))ˣ →* G` for `q ∣ f`.
4. **Tame & wild conductor bounds (`tame_units_ker_le`, `wild_units_ker_le`):**
   - For any prime `q ∤ |G|`, every hom `(ZMod (q^e))ˣ →* G` (`e ≥ 1`) kills
     `ker (ZMod.unitsMap (q ∣ q^e))`.
   - For any prime `q` (including `q = 2` and `q ∣ |G|`), every hom `(ZMod (q^e))ˣ →* G`
     kills `ker (ZMod.unitsMap (q ^ (v_q(|G|) + 2) ∣ q^e))` whenever `e ≥ v_q(|G|) + 2`.
5. **Tame prime-power bijection:** for every prime `q`, choosing a cyclic generator of `(ZMod q)ˣ`
   identifies nontrivial homomorphisms `(ZMod q)ˣ →* G` bijectively with `tameInertiaElems G q`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace ECPoints.Conductor

open Filter Topology
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Marked
open scoped Classical BigOperators

/-! ## 1. Finite product `CyclMod f` and the continuous surjection `cyclModMap f : GQ →* CyclMod f` -/

/-- Prime-power unit product `∏_{q ∈ f.primeFactors} (ZMod (q ^ v_q(f)))ˣ`. -/
abbrev CyclMod (f : ℕ) : Type :=
  ∀ q : f.primeFactors, (ZMod (q.1 ^ f.factorization q.1))ˣ

instance fintype_cyclMod (f : ℕ) : Fintype (CyclMod f) := by
  have hne : ∀ q : f.primeFactors, NeZero (q.1 ^ f.factorization q.1) := fun q =>
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.2).ne_zero⟩
  infer_instance

/-- Canonical prime-power cyclotomic character at a single prime `q` modulo `q ^ e`. -/
def cyclPowMap (q : Nat.Primes) (e : ℕ) : GQ →* (ZMod (q.val ^ e))ˣ :=
  (Units.map (PadicInt.toZModPow e).toMonoidHom).comp (North.cycl q)

lemma cyclPowMap_val (q : Nat.Primes) (e : ℕ) (g : GQ) :
    ((cyclPowMap q e g : (ZMod (q.val ^ e))ˣ) : ZMod (q.val ^ e)) =
      PadicInt.toZModPow e (North.cycl q g : ℤ_[q]) :=
  rfl

lemma cyclPowMap_continuous (q : Nat.Primes) (e : ℕ) :
    Continuous (cyclPowMap q e) :=
  (Units.continuous_map (f := (PadicInt.toZModPow e).toMonoidHom)
    (North.continuous_toZModPow e)).comp (North.continuous_cycl q)

lemma cyclPowMap_unram {p q : Nat.Primes} (hne : p ≠ q) (e : ℕ)
    {g : GLoc q} (hg : g ∈ inertia q) :
    cyclPowMap p e (loc q g) = 1 := by
  apply Units.ext
  rw [cyclPowMap_val, North.cycl_unram hne hg, Units.val_one, map_one, Units.val_one]

lemma cyclPowMap_onto_inertia (q : Nat.Primes) (e : ℕ) (a : (ZMod (q.val ^ e))ˣ) :
    ∃ g ∈ inertia q, cyclPowMap q e (loc q g) = a := by
  obtain ⟨g, hg, he⟩ := North.cycl_onto_mod q e a
  exact ⟨g, hg, Units.ext he⟩

lemma cyclPowMap_cast {q : Nat.Primes} {e₁ e₂ : ℕ} (hle : e₁ ≤ e₂) (g : GQ) :
    ZMod.unitsMap (Nat.pow_dvd_pow q.val hle) (cyclPowMap q e₂ g) = cyclPowMap q e₁ g := by
  apply Units.ext
  change ZMod.castHom (Nat.pow_dvd_pow q.val hle) (ZMod (q.val ^ e₁))
      (PadicInt.toZModPow e₂ (North.cycl q g : ℤ_[q])) =
    PadicInt.toZModPow e₁ (North.cycl q g : ℤ_[q])
  exact PadicInt.cast_toZModPow e₁ e₂ hle (North.cycl q g : ℤ_[q])

/-- Product cyclotomic reduction map `cyclModMap f : GQ →* CyclMod f`. -/
def cyclModMap (f : ℕ) : GQ →* CyclMod f where
  toFun g q := cyclPowMap ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩ (f.factorization q.1) g
  map_one' := funext fun _ => map_one _
  map_mul' g h := funext fun _ => map_mul _ g h

lemma cyclModMap_continuous (f : ℕ) :
    letI : TopologicalSpace (CyclMod f) := ⊥
    Continuous (cyclModMap f) := by
  let : TopologicalSpace (CyclMod f) := ⊥
  have hdisc : DiscreteTopology (CyclMod f) := ⟨rfl⟩
  -- Compare with product topology on finite discrete spaces.
  have hcont_pi : @Continuous GQ (CyclMod f) _ Pi.topologicalSpace (cyclModMap f) :=
    continuous_pi fun q => by
      let qp : Nat.Primes := ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
      exact cyclPowMap_continuous qp (f.factorization q.1)
  have htop_eq : (Pi.topologicalSpace : TopologicalSpace (CyclMod f)) = ⊥ := by
    have : @DiscreteTopology (CyclMod f) Pi.topologicalSpace := Pi.discreteTopology
    exact DiscreteTopology.eq_bot
  rwa [← htop_eq]

/-- Coordinate embedding `ι_q : (ZMod (q ^ v_q(f)))ˣ →* CyclMod f` putting `1` on all other primes. -/
def cyclModIncl (f : ℕ) (q : f.primeFactors) :
    (ZMod (q.1 ^ f.factorization q.1))ˣ →* CyclMod f where
  toFun a r := if h : r = q then h ▸ a else 1
  map_one' := by
    funext r
    split_ifs with h
    · subst h; rfl
    · rfl
  map_mul' a b := by
    funext r
    change (if h : r = q then h ▸ (a * b) else 1) =
      (if h : r = q then h ▸ a else 1) * (if h : r = q then h ▸ b else 1)
    split_ifs with h
    · subst h; rfl
    · simp

lemma cyclModIncl_apply_self (f : ℕ) (q : f.primeFactors) (a : (ZMod (q.1 ^ f.factorization q.1))ˣ) :
    cyclModIncl f q a q = a := by
  simp [cyclModIncl]

lemma cyclModIncl_apply_ne (f : ℕ) {q r : f.primeFactors} (hne : r ≠ q)
    (a : (ZMod (q.1 ^ f.factorization q.1))ˣ) :
    cyclModIncl f q a r = 1 := by
  simp [cyclModIncl, hne]

/-- Every coordinate element `cyclModIncl f q a` is hit by an inertia element at `q`! -/
lemma exists_inertia_cyclModMap_eq_incl (f : ℕ) (q : f.primeFactors)
    (a : (ZMod (q.1 ^ f.factorization q.1))ˣ) :
    let qp : Nat.Primes := ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
    ∃ g ∈ inertia qp, cyclModMap f (loc qp g) = cyclModIncl f q a := by
  intro qp
  obtain ⟨g, hg, he⟩ := cyclPowMap_onto_inertia qp (f.factorization q.1) a
  refine ⟨g, hg, funext fun r => ?_⟩
  by_cases hrq : r = q
  · subst hrq
    rw [cyclModIncl_apply_self]
    exact he
  · rw [cyclModIncl_apply_ne f hrq]
    let rp : Nat.Primes := ⟨r.1, Nat.prime_of_mem_primeFactors r.2⟩
    have hne : rp ≠ qp := fun h => hrq (Subtype.ext (congrArg (Subtype.val : Nat.Primes → ℕ) h))
    exact cyclPowMap_unram hne (f.factorization r.1) hg

/-- For every prime `q ∉ f.primeFactors`, `inertia q` maps to `1` under `cyclModMap f`. -/
lemma cyclModMap_loc_inertia_eq_one_of_not_mem (f : ℕ) {q : Nat.Primes}
    (hq : q.val ∉ f.primeFactors) {g : GLoc q} (hg : g ∈ inertia q) :
    cyclModMap f (loc q g) = 1 := by
  funext r
  let rp : Nat.Primes := ⟨r.1, Nat.prime_of_mem_primeFactors r.2⟩
  have hne : rp ≠ q := fun h => hq (by rw [← congrArg Subtype.val h]; exact r.2)
  exact cyclPowMap_unram hne (f.factorization r.1) hg

/-- For every `q ∈ f.primeFactors` and `g ∈ inertia q`, `cyclModMap f (loc q g)` lies in the
image of `cyclModIncl f q`. -/
lemma cyclModMap_loc_inertia_eq_incl (f : ℕ) (q : f.primeFactors)
    {g : GLoc ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩}
    (hg : g ∈ inertia ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩) :
    let qp : Nat.Primes := ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
    cyclModMap f (loc qp g) = cyclModIncl f q (cyclPowMap qp (f.factorization q.1) (loc qp g)) := by
  intro qp
  funext r
  by_cases hrq : r = q
  · subst hrq; rw [cyclModIncl_apply_self]; rfl
  · rw [cyclModIncl_apply_ne f hrq]
    let rp : Nat.Primes := ⟨r.1, Nat.prime_of_mem_primeFactors r.2⟩
    have hne : rp ≠ qp := fun h => hrq (Subtype.ext (congrArg (Subtype.val : Nat.Primes → ℕ) h))
    exact cyclPowMap_unram hne (f.factorization r.1) hg

/-- `cyclModMap f : GQ →* CyclMod f` is surjective! -/
theorem cyclModMap_surjective (f : ℕ) : Function.Surjective (cyclModMap f) := by
  intro a
  -- Express `a` as a finite product of `cyclModIncl f q (a q)` over `q ∈ f.primeFactors.attach`.
  have hprod : ∀ s : Finset f.primeFactors,
      ∃ g : GQ, ∀ r : f.primeFactors,
        cyclModMap f g r = if r ∈ s then a r else 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, fun r => by simp⟩
    | @insert q s hq ih =>
      obtain ⟨g₁, hg₁⟩ := ih
      obtain ⟨h, _, hh⟩ := exists_inertia_cyclModMap_eq_incl f q (a q)
      let qp : Nat.Primes := ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
      refine ⟨loc qp h * g₁, fun r => ?_⟩
      rw [map_mul]
      change cyclModMap f (loc qp h) r * cyclModMap f g₁ r = _
      rw [hh, hg₁ r]
      by_cases hrq : r = q
      · subst hrq
        rw [cyclModIncl_apply_self]
        simp [hq]
      · rw [cyclModIncl_apply_ne f hrq, one_mul]
        simp [Finset.mem_insert, hrq]
  obtain ⟨g, hg⟩ := hprod Finset.univ
  exact ⟨g, funext fun r => by simpa using hg r⟩

/-- **Exact Kernel Identity:** `(cyclModMap f).ker = (cyclotomicSubfield f).fixingSubgroup`
for every positive integer `f > 0`! -/
theorem ker_cyclModMap_eq_fixingSubgroup {f : ℕ} (hf : 0 < f) :
    (cyclModMap f).ker = (cyclotomicSubfield f).fixingSubgroup := by
  ext g
  rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hg x hx
    have hfix : ∀ ζ : QB, ζ ^ f = 1 → g ζ = ζ := by
      intro ζ hζ
      by_cases hf1 : f = 1
      · subst hf1
        rw [pow_one] at hζ
        rw [hζ, map_one]
      · -- Induct on any finite subset `S ⊆ f.primeFactors`: for `M = ∏_{q ∈ S} q^{v_q(f)}`,
        -- `g` fixes every `M`-th root of unity!
        have hind : ∀ (S : Finset ℕ), S ⊆ f.primeFactors →
            ∀ (w : QB), w ^ (∏ q ∈ S, q ^ f.factorization q) = 1 → g w = w := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro _ w hw
            simp only [Finset.prod_empty, pow_one] at hw
            rw [hw, map_one]
          | @insert q S hqS ih =>
            intro hsub w hw
            have hq_mem : q ∈ f.primeFactors := hsub (Finset.mem_insert_self ..)
            have hS_sub : S ⊆ f.primeFactors := fun r hr => hsub (Finset.mem_insert_of_mem hr)
            have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
            set A := q ^ f.factorization q
            set B := ∏ r ∈ S, r ^ f.factorization r
            have hAB : ∏ r ∈ insert q S, r ^ f.factorization r = A * B :=
              Finset.prod_insert hqS
            rw [hAB] at hw
            have hcop : Nat.Coprime A B := by
              refine Nat.Coprime.prod_right fun r hr => ?_
              have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (hS_sub hr)
              have hne : q ≠ r := fun h => hqS (h ▸ hr)
              exact (hq_prime.coprime_iff_not_dvd.mpr
                (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq_prime hr_prime).mp hd))).pow _ _
            -- By Bezout, `1 = a * A + b * B` in `ℤ`, so `w = (w^A)^a * (w^B)^b`!
            have hbez : (Nat.gcdA A B : ℤ) * (A : ℤ) + (Nat.gcdB A B : ℤ) * (B : ℤ) = 1 := by
              have h := Nat.gcd_eq_gcd_ab A B
              rw [hcop.gcd_eq_one, Nat.cast_one] at h
              linarith
            have hw_ne0 : w ≠ 0 := by
              intro h0
              have hAB_pos : 0 < A * B := by
                have hApos : 0 < A := pow_pos hq_prime.pos _
                have hBpos : 0 < B := Finset.prod_pos fun r hr =>
                  pow_pos (Nat.prime_of_mem_primeFactors (hS_sub hr)).pos _
                exact Nat.mul_pos hApos hBpos
              rw [h0, zero_pow hAB_pos.ne'] at hw
              exact zero_ne_one hw
            have hw_decomp : w = (w ^ A) ^ (Nat.gcdA A B) * (w ^ B) ^ (Nat.gcdB A B) := by
              rw [← zpow_natCast w A, ← zpow_natCast w B, ← zpow_mul, ← zpow_mul,
                  ← zpow_add₀ hw_ne0, mul_comm (A : ℤ), mul_comm (B : ℤ), hbez, zpow_one]
            -- `w ^ A` is a `B`-th root of unity, fixed by `ih`!
            have hwA_fix : g (w ^ A) = w ^ A := by
              refine ih hS_sub (w ^ A) ?_
              rw [← pow_mul]
              exact hw
            -- `w ^ B` is an `A`-th root of unity (`q ^ v_q(f)`), fixed by `North.cycl_pow` + `hg`!
            have hwB_fix : g (w ^ B) = w ^ B := by
              let qp : Nat.Primes := ⟨q, hq_prime⟩
              have : Fact qp.val.Prime := ⟨hq_prime⟩
              have hwB_pow : (w ^ B) ^ (qp.val ^ f.factorization q) = 1 := by
                rw [← pow_mul, mul_comm B]
                exact hw
              have hpow := North.cycl_pow qp g hwB_pow
              have hq1 : cyclPowMap qp (f.factorization q) g = 1 := by
                have := congrFun hg ⟨q, hq_mem⟩
                exact this
              have hval1 : PadicInt.toZModPow (f.factorization q) (North.cycl qp g : ℤ_[qp]) = 1 := by
                simpa [cyclPowMap_val] using congrArg Units.val hq1
              rw [hpow, hval1]
              have hval_one : (1 : ZMod (qp.val ^ f.factorization q)).val = 1 := by
                have he_pos : 0 < f.factorization q :=
                  hq_prime.factorization_pos_of_dvd hf.ne' (Nat.dvd_of_mem_primeFactors hq_mem)
                have hgt1 : 1 < qp.val ^ f.factorization q := one_lt_pow₀ hq_prime.one_lt he_pos.ne'
                have : Fact (1 < qp.val ^ f.factorization q) := ⟨hgt1⟩
                exact ZMod.val_one _
              rw [hval_one, pow_one]
            rw [hw_decomp, map_mul, map_zpow₀, map_zpow₀, hwA_fix, hwB_fix]
        have hfac : ∏ q ∈ f.primeFactors, q ^ f.factorization q = f :=
          Nat.prod_factorization_pow_eq_self hf.ne'
        exact hind f.primeFactors Finset.Subset.rfl ζ (hfac.symm ▸ hζ)
    -- Since `g` is a `ℚ`-algebra automorphism fixing every generator of `cyclotomicSubfield f`,
    -- `g` fixes every `x ∈ cyclotomicSubfield f`.
    have hle : cyclotomicSubfield f ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      rw [cyclotomicSubfield, IntermediateField.adjoin_le_iff]
      intro ζ hζ
      change ∀ τ : Subgroup.zpowers g, τ.1 ζ = ζ
      rintro ⟨_, k, rfl⟩
      -- `g ^ k` fixes `ζ` since `g ζ = ζ`.
      have hgk : ∀ n : ℤ, (g ^ n) ζ = ζ := by
        intro n
        induction n using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hfix ζ hζ, ih]
        | pred n ih =>
          have hinv : g⁻¹ ζ = ζ := by
            apply g.injective
            rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hfix ζ hζ]
          rw [zpow_sub, zpow_one, AlgEquiv.mul_apply, hinv, ih]
      exact hgk k
    have hmem : x ∈ IntermediateField.fixedField (Subgroup.zpowers g) := hle hx
    exact hmem ⟨g, Subgroup.mem_zpowers g⟩
  · intro hg
    funext q
    let qp : Nat.Primes := ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
    have : Fact qp.val.Prime := ⟨qp.property⟩
    set e := f.factorization q.1
    have hqe_dvd : q.1 ^ e ∣ f := Nat.ordProj_dvd f q.1
    have hqe_ne0 : q.1 ^ e ≠ 0 := pow_ne_zero e qp.property.ne_zero
    let z : QB := North.zeta (q.1 ^ e)
    have hz_prim : IsPrimitiveRoot z (q.1 ^ e) := North.primitive_zeta hqe_ne0
    have hz_pow_qe : z ^ (q.1 ^ e) = 1 := hz_prim.pow_eq_one
    have hz_pow_f : z ^ f = 1 := by
      rcases hqe_dvd with ⟨c, hc⟩
      rw [hc, pow_mul, hz_pow_qe, one_pow]
    have hz_mem : z ∈ cyclotomicSubfield f :=
      IntermediateField.subset_adjoin ℚ _ hz_pow_f
    have hgz : g z = z := hg z hz_mem
    have hpow := North.cycl_pow qp g hz_pow_qe
    rw [hgz] at hpow
    -- `z ^ k = z` with `k < q^e` and `z` primitive `q^e`-th root ⇒ `k = 1` ⇒ `toZModPow = 1`!
    set k := (PadicInt.toZModPow e (North.cycl qp g : ℤ_[qp])).val
    have he_pos : 0 < e :=
      qp.property.factorization_pos_of_dvd hf.ne' (Nat.dvd_of_mem_primeFactors q.2)
    have hgt1 : 1 < q.1 ^ e := one_lt_pow₀ qp.property.one_lt he_pos.ne'
    have : NeZero (q.1 ^ e) := ⟨hqe_ne0⟩
    have hk_lt : k < q.1 ^ e := ZMod.val_lt _
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      rw [hk0, pow_zero] at hpow
      exact hz_prim.ne_one hgt1 hpow
    have hz_ne0 : z ≠ 0 := hz_prim.ne_zero hqe_ne0
    have hzk1 : z ^ (k - 1) = 1 := by
      apply mul_left_cancel₀ hz_ne0
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk_ne0), mul_one]
      exact hpow.symm
    have hdvd : q.1 ^ e ∣ k - 1 := hz_prim.dvd_of_pow_eq_one (k - 1) hzk1
    have hk1 : k = 1 := by
      have h0 : k - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    apply Units.ext
    change ((cyclPowMap qp e g : (ZMod (qp.val ^ e))ˣ) : ZMod (qp.val ^ e)) = 1
    rw [cyclPowMap_val]
    have hcast : ((k : ℕ) : ZMod (qp.val ^ e)) = 1 := by rw [hk1, Nat.cast_one]
    simpa [k, ZMod.natCast_zmod_val] using hcast

/-- Projection `cyclModProj d f : CyclMod f →* CyclMod d` whenever `0 < d`, `0 < f`, and `d ∣ f`. -/
def cyclModProj {d f : ℕ} (hd : 0 < d) (hf : 0 < f) (hdf : d ∣ f) : CyclMod f →* CyclMod d where
  toFun a q :=
    let qp : Nat.Primes := ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
    have hqf : q.1 ∈ f.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨qp.property, (Nat.dvd_of_mem_primeFactors q.2).trans hdf, hf.ne'⟩
    have hle : d.factorization q.1 ≤ f.factorization q.1 :=
      (Nat.factorization_le_iff_dvd hd.ne' hf.ne').mpr hdf q.1
    ZMod.unitsMap (Nat.pow_dvd_pow q.1 hle) (a ⟨q.1, hqf⟩)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

lemma cyclModProj_comp_cyclModMap {d f : ℕ} (hd : 0 < d) (hf : 0 < f) (hdf : d ∣ f) (g : GQ) :
    cyclModProj hd hf hdf (cyclModMap f g) = cyclModMap d g := by
  funext q
  have hle : d.factorization q.1 ≤ f.factorization q.1 :=
    (Nat.factorization_le_iff_dvd hd.ne' hf.ne').mpr hdf q.1
  exact cyclPowMap_cast (q := ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩) hle g

/-! ## 2. Exact `MarkedExt G` factoring and `Marked.inertiaImage` formula -/

section MarkedFactoring

variable {G : Type} [CommGroup G] [Fintype G]

attribute [local instance] isGalois_fixedField

/-- Lift a `MarkedExt G` with `fixedField φ ≤ cyclotomicSubfield f` (`0 < f`) to a unique
surjective homomorphism `CyclMod f →* G`. -/
def markedToCyclMod {f : ℕ} (hf : 0 < f) (φ : MarkedExt G)
    (hle : fixedField φ ≤ cyclotomicSubfield f) : CyclMod f →* G :=
  (QuotientGroup.lift (cyclModMap f).ker φ.1 (fun g hg => by
    rw [ker_cyclModMap_eq_fixingSubgroup hf] at hg
    have hsub : (cyclotomicSubfield f).fixingSubgroup ≤ (fixedField φ).fixingSubgroup :=
      IntermediateField.fixingSubgroup_antitone hle
    rw [fixingSubgroup_fixedField_eq_ker] at hsub
    exact hsub hg)).comp
    (QuotientGroup.quotientKerEquivOfSurjective (cyclModMap f) (cyclModMap_surjective f)).symm.toMonoidHom

theorem markedToCyclMod_comp {f : ℕ} (hf : 0 < f) (φ : MarkedExt G)
    (hle : fixedField φ ≤ cyclotomicSubfield f) (g : GQ) :
    markedToCyclMod hf φ hle (cyclModMap f g) = φ.1 g := by
  unfold markedToCyclMod
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hq : (QuotientGroup.quotientKerEquivOfSurjective (cyclModMap f)
      (cyclModMap_surjective f)).symm (cyclModMap f g) = QuotientGroup.mk g :=
    (QuotientGroup.quotientKerEquivOfSurjective (cyclModMap f)
      (cyclModMap_surjective f)).symm_apply_apply (QuotientGroup.mk g)
  rw [hq]
  rfl

theorem markedToCyclMod_surjective {f : ℕ} (hf : 0 < f) (φ : MarkedExt G)
    (hle : fixedField φ ≤ cyclotomicSubfield f) :
    Function.Surjective (markedToCyclMod hf φ hle) := by
  intro y
  obtain ⟨g, rfl⟩ := φ.2.2 y
  exact ⟨cyclModMap f g, markedToCyclMod_comp hf φ hle g⟩

omit [Fintype G] in
lemma continuous_comp_cyclModMap {f : ℕ} (ψ : CyclMod f →* G) :
    letI : TopologicalSpace G := ⊥
    Continuous (ψ.comp (cyclModMap f)) := by
  let : TopologicalSpace G := ⊥
  let : TopologicalSpace (CyclMod f) := ⊥
  have : DiscreteTopology (CyclMod f) := ⟨rfl⟩
  have hψ : Continuous (ψ : CyclMod f → G) := continuous_of_discreteTopology
  exact hψ.comp (cyclModMap_continuous f)

/-- Construct a `MarkedExt G` from any surjective homomorphism `ψ : CyclMod f →* G`. -/
def cyclModToMarked {f : ℕ} (ψ : CyclMod f →* G) (hsurj : Function.Surjective ψ) : MarkedExt G :=
  ⟨ψ.comp (cyclModMap f),
    continuous_comp_cyclModMap ψ,
    hsurj.comp (cyclModMap_surjective f)⟩

/-- `fixedField (cyclModToMarked ψ hsurj) ≤ cyclotomicSubfield f` (hence `kwConductor ≤ f`!). -/
theorem fixedField_cyclModToMarked_le {f : ℕ} (hf : 0 < f)
    (ψ : CyclMod f →* G) (hsurj : Function.Surjective ψ) :
    fixedField (cyclModToMarked ψ hsurj) ≤ cyclotomicSubfield f := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (cyclotomicSubfield f),
      ← ker_cyclModMap_eq_fixingSubgroup hf]
  refine IntermediateField.fixedField_antitone ?_
  intro g hg
  rw [MonoidHom.mem_ker] at hg ⊢
  change ψ (cyclModMap f g) = 1
  rw [hg, map_one]

/-- Therefore `kwConductor (fixedField (cyclModToMarked ψ hsurj)) ≤ f` for `0 < f`! -/
theorem kwConductor_cyclModToMarked_le {f : ℕ} (hf : 0 < f)
    (ψ : CyclMod f →* G) (hsurj : Function.Surjective ψ) :
    kwConductor (fixedField (cyclModToMarked ψ hsurj)) ≤ f :=
  Nat.sInf_le ⟨hf, fixedField_cyclModToMarked_le hf ψ hsurj⟩

/-- If `ψ : CyclMod f →* G` factors through `cyclModProj hd hf hdf` (`0 < d`, `0 < f`, `d ∣ f`),
then `fixedField φ ≤ cyclotomicSubfield d`! -/
theorem fixedField_le_cyclotomic_of_factors {d f : ℕ} (hd : 0 < d) (hf : 0 < f) (hdf : d ∣ f)
    (φ : MarkedExt G) (hle : fixedField φ ≤ cyclotomicSubfield f)
    (hker : (cyclModProj hd hf hdf).ker ≤ (markedToCyclMod hf φ hle).ker) :
    fixedField φ ≤ cyclotomicSubfield d := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (cyclotomicSubfield d),
      ← ker_cyclModMap_eq_fixingSubgroup hd]
  refine IntermediateField.fixedField_antitone ?_
  intro g hg
  rw [MonoidHom.mem_ker] at hg ⊢
  rw [← markedToCyclMod_comp hf φ hle g]
  apply hker
  rw [MonoidHom.mem_ker, cyclModProj_comp_cyclModMap hd hf hdf g]
  exact hg

/-- **Exact Inertia Image for Cyclotomic Markings:**
- If `q ∤ f`, `Marked.inertiaImage (galEquiv φ) q = ⊥`.
- If `q ∈ f.primeFactors`, `Marked.inertiaImage (galEquiv φ) q = ((markedToCyclMod hf φ hle).comp (cyclModIncl f q)).range`. -/
theorem inertiaImage_eq_bot_of_not_mem {f : ℕ} (hf : 0 < f) (φ : MarkedExt G)
    (hle : fixedField φ ≤ cyclotomicSubfield f) {q : Nat.Primes} (hq : q.val ∉ f.primeFactors) :
    Marked.inertiaImage (galEquiv φ) q = ⊥ := by
  rw [marked_inertiaImage_eq, eq_bot_iff]
  rintro x ⟨g, hg, rfl⟩
  simp only [MonoidHom.comp_apply, Subgroup.mem_bot]
  rw [← markedToCyclMod_comp hf φ hle, cyclModMap_loc_inertia_eq_one_of_not_mem f hq hg, map_one]

theorem inertiaImage_eq_coord_range {f : ℕ} (hf : 0 < f) (φ : MarkedExt G)
    (hle : fixedField φ ≤ cyclotomicSubfield f) (q : f.primeFactors) :
    let qp : Nat.Primes := ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
    Marked.inertiaImage (galEquiv φ) qp =
      ((markedToCyclMod hf φ hle).comp (cyclModIncl f q)).range := by
  intro qp
  rw [marked_inertiaImage_eq]
  ext x
  simp only [Subgroup.mem_map, MonoidHom.mem_range, MonoidHom.comp_apply]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨cyclPowMap qp (f.factorization q.1) (loc qp g), ?_⟩
    rw [← markedToCyclMod_comp hf φ hle, cyclModMap_loc_inertia_eq_incl f q hg]
  · rintro ⟨a, rfl⟩
    obtain ⟨g, hg, he⟩ := exists_inertia_cyclModMap_eq_incl f q a
    exact ⟨g, hg, by rw [← markedToCyclMod_comp hf φ hle, he]⟩

end MarkedFactoring

/-! ## 3. Tame and wild conductor bounds for homomorphisms `(ZMod (q^e))ˣ →* G` -/

/-- **Tame Bound:** If `q` is prime with `¬ q ∣ Fintype.card G` and `1 ≤ e`, then every
homomorphism `ψ : (ZMod (q ^ e))ˣ →* G` kills `ker (ZMod.unitsMap (q ∣ q ^ e))`. -/
theorem tame_units_ker_le {G : Type*} [Group G] [Fintype G]
    {q : ℕ} (hq : q.Prime) (hndvd : ¬ q ∣ Fintype.card G) {e : ℕ} (he : 1 ≤ e)
    (ψ : (ZMod (q ^ e))ˣ →* G) :
    (ZMod.unitsMap (dvd_pow_self q (by omega : e ≠ 0))).ker ≤ ψ.ker := by
  have : NeZero (q ^ e) := ⟨pow_ne_zero e hq.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  set f := ZMod.unitsMap (dvd_pow_self q (by omega : e ≠ 0))
  have hf_surj : Function.Surjective f := ZMod.unitsMap_surjective _
  -- `Nat.card f.ker * φ(q) = φ(q ^ e) = q ^ (e - 1) * φ(q)`, so `Nat.card f.ker = q ^ (e - 1)`.
  have hcard_mul : Nat.card f.ker * Nat.card (ZMod q)ˣ = Nat.card (ZMod (q ^ e))ˣ := by
    have h1 := Subgroup.card_mul_index f.ker
    have hidx : f.ker.index = Nat.card (ZMod q)ˣ := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv,
          Subgroup.index_eq_card]
    rw [hidx] at h1
    exact h1
  have hcard_mul' : Nat.card f.ker * q.totient = (q ^ e).totient := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using hcard_mul
  rw [Nat.totient_prime_pow hq (by omega), Nat.totient_prime hq, mul_comm (q ^ (e - 1))] at hcard_mul'
  have hker_card : Nat.card f.ker = q ^ (e - 1) :=
    Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq.one_lt) (by linarith)
  intro x hx
  rw [MonoidHom.mem_ker]
  have hx_pow : x ^ (q ^ (e - 1)) = 1 := by
    have h := pow_card_eq_one' (x := (⟨x, hx⟩ : f.ker))
    rw [hker_card] at h
    exact congrArg Subtype.val h
  have hψ_pow1 : ψ x ^ (q ^ (e - 1)) = 1 := by rw [← map_pow, hx_pow, map_one]
  have hψ_pow2 : ψ x ^ Fintype.card G = 1 := pow_card_eq_one
  have hcop : Nat.Coprime (q ^ (e - 1)) (Fintype.card G) :=
    (hq.coprime_iff_not_dvd.mpr hndvd).pow_left (e - 1)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
    (orderOf_dvd_of_pow_eq_one hψ_pow1) (orderOf_dvd_of_pow_eq_one hψ_pow2))

/-- Elementary binomial Hensel lifting of `q`-th roots in `ℤ / q^e ℤ` (`r ≥ 2`, `r + 1 ≤ e`):
every integer `x ≡ 1 (mod q ^ (r + 1))` has a `q`-th root `y ≡ 1 (mod q ^ r)` modulo `q ^ e`. -/
lemma exists_qth_root_mod_pow {q : ℕ} (hq : q.Prime) {r : ℕ} (hr : 2 ≤ r) :
    ∀ e : ℕ, ∀ x : ℤ, (q : ℤ) ^ (r + 1) ∣ x - 1 →
      ∃ y : ℤ, (q : ℤ) ^ r ∣ y - 1 ∧ (q : ℤ) ^ e ∣ y ^ q - x := by
  intro e
  induction e with
  | zero =>
    intro x _
    exact ⟨1, by simp, by simp⟩
  | succ e ih =>
    intro x hx
    by_cases he : e < r + 1
    · -- `e + 1 ≤ r + 1`, so `y = 1` already works!
      refine ⟨1, by simp, ?_⟩
      rw [one_pow]
      have hdvd : (q : ℤ) ^ (e + 1) ∣ (q : ℤ) ^ (r + 1) := pow_dvd_pow (q : ℤ) (by omega)
      exact dvd_neg.mp (by simpa [neg_sub] using hdvd.trans hx)
    · -- `r + 1 ≤ e` (so `3 ≤ e` since `2 ≤ r`).
      have he3 : 3 ≤ e := by omega
      obtain ⟨y₀, hy₀_r, hy₀_e⟩ := ih x hx
      rcases hy₀_e with ⟨c, hc⟩
      -- `y₀ ^ q - x = (q : ℤ)^e * c`, so `x - y₀ ^ q = (q : ℤ)^e * (-c)`.
      -- Find `a : ℤ` such that `(q : ℤ) ∣ a * y₀^(q - 1) + c` (possible since `q ∤ y₀`).
      have hq_not_dvd_y0 : ¬ ((q : ℤ) ∣ y₀) := by
        intro hd
        have hq_dvd_sub : (q : ℤ) ∣ y₀ - 1 := (pow_dvd_pow (q : ℤ) (by omega : 1 ≤ r)).trans hy₀_r |>
          fun h => by simpa using h
        have h1 : (q : ℤ) ∣ 1 := by
          have : (1 : ℤ) = y₀ - (y₀ - 1) := by ring
          rw [this]
          exact dvd_sub hd hq_dvd_sub
        have hq1 := Int.natAbs_dvd_natAbs.mpr h1
        simp only [Int.natAbs_natCast, Int.natAbs_one, Nat.dvd_one] at hq1
        exact hq.ne_one hq1
      have hcop_y0 : IsCoprime (y₀ ^ (q - 1)) (q : ℤ) := by
        have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
        exact (hprimeZ.coprime_iff_not_dvd.mpr hq_not_dvd_y0).symm.pow_left
      obtain ⟨u, v, huv⟩ := hcop_y0
      let a : ℤ := -c * u
      have ha_cong : (q : ℤ) ∣ a * y₀ ^ (q - 1) + c := by
        refine ⟨c * v, ?_⟩
        dsimp [a]
        linear_combination -c * huv
      let y : ℤ := y₀ + a * (q : ℤ) ^ (e - 1)
      refine ⟨y, ?_, ?_⟩
      · -- `(q : ℤ)^r ∣ y - 1` since `r ≤ e - 1`.
        have hsub : y - 1 = (y₀ - 1) + a * (q : ℤ) ^ (e - 1) := by dsimp [y]; ring
        rw [hsub]
        exact dvd_add hy₀_r (dvd_mul_of_dvd_right (pow_dvd_pow (q : ℤ) (by omega)) a)
      · -- Expand `y ^ q = (y₀ + a * q^(e-1)) ^ q` using `add_pow`.
        have hpow_exp :
            y ^ q = y₀ ^ q + (q : ℤ) * a * y₀ ^ (q - 1) * (q : ℤ) ^ (e - 1) +
              ∑ j ∈ Finset.Icc 2 q,
                (a * (q : ℤ) ^ (e - 1)) ^ j * y₀ ^ (q - j) * (q.choose j : ℤ) := by
          dsimp [y]
          rw [add_comm y₀, add_pow]
          have hrange : Finset.range (q + 1) = insert 0 (insert 1 (Finset.Icc 2 q)) := by
            ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
            have := hq.two_le; omega
          have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 q) := by simp
          have h1_not : (1 : ℕ) ∉ Finset.Icc 2 q := by simp
          rw [hrange, Finset.sum_insert h0_not, Finset.sum_insert h1_not]
          simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
            pow_one, Nat.choose_one_right]
          ring
        have hqe_eq : (q : ℤ) * a * y₀ ^ (q - 1) * (q : ℤ) ^ (e - 1) =
            (q : ℤ) ^ e * (a * y₀ ^ (q - 1)) := by
          have : (q : ℤ) * (q : ℤ) ^ (e - 1) = (q : ℤ) ^ e := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          calc
            (q : ℤ) * a * y₀ ^ (q - 1) * (q : ℤ) ^ (e - 1)
                = ((q : ℤ) * (q : ℤ) ^ (e - 1)) * (a * y₀ ^ (q - 1)) := by ring
            _ = (q : ℤ) ^ e * (a * y₀ ^ (q - 1)) := by rw [this]
        have hdiff : y ^ q - x =
            (q : ℤ) ^ e * (a * y₀ ^ (q - 1) + c) +
            ∑ j ∈ Finset.Icc 2 q,
              (a * (q : ℤ) ^ (e - 1)) ^ j * y₀ ^ (q - j) * (q.choose j : ℤ) := by
          rw [hpow_exp, hqe_eq]
          linear_combination hc
        rw [hdiff]
        refine dvd_add ?_ (Finset.dvd_sum fun j hj => ?_)
        · rcases ha_cong with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [hk, pow_succ]
          ring
        · have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
          have hje : e + 1 ≤ (e - 1) * j := by
            have hmul : (e - 1) * 2 ≤ (e - 1) * j := Nat.mul_le_mul_left (e - 1) hj2
            omega
          rw [mul_pow, ← pow_mul]
          refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _) _
          exact pow_dvd_pow (q : ℤ) hje

/-- Iterated `q`-th roots: if `x ≡ 1 (mod q ^ (v + 2))`, then `x` is a `q^v`-th power mod `q^e`
of an element `z ≡ 1 (mod q ^ 2)`. -/
lemma exists_qpow_root_mod_pow {q : ℕ} (hq : q.Prime) (e : ℕ) :
    ∀ v : ℕ, ∀ x : ℤ, (q : ℤ) ^ (v + 2) ∣ x - 1 →
      ∃ z : ℤ, (q : ℤ) ^ 2 ∣ z - 1 ∧ (q : ℤ) ^ e ∣ z ^ (q ^ v) - x := by
  intro v
  induction v with
  | zero =>
    intro x hx
    exact ⟨x, by simpa using hx, by simp⟩
  | succ v ih =>
    intro x hx
    have hx' : (q : ℤ) ^ ((v + 2) + 1) ∣ x - 1 := by
      simpa [Nat.add_assoc] using hx
    obtain ⟨y, hy_r, hy_e⟩ := exists_qth_root_mod_pow hq (r := v + 2) (by omega) e x hx'
    obtain ⟨z, hz_2, hz_e⟩ := ih y hy_r
    refine ⟨z, hz_2, ?_⟩
    rw [pow_succ, pow_mul]
    -- `z^(q^v) ≡ y (mod q^e)` ⇒ `(z^(q^v))^q ≡ y^q ≡ x (mod q^e)`!
    have hpow_dvd : (q : ℤ) ^ e ∣ (z ^ (q ^ v)) ^ q - y ^ q :=
      hz_e.trans (sub_dvd_pow_sub_pow (z ^ (q ^ v)) y q)
    have hsum : (z ^ (q ^ v)) ^ q - x = ((z ^ (q ^ v)) ^ q - y ^ q) + (y ^ q - x) := by ring
    rw [hsum]
    exact dvd_add hpow_dvd hy_e

/-- **Wild Conductor Bound:** For ANY prime `q` (including `q = 2` and `q ∣ |G|`) and any
`e ≥ v_q(|G|) + 2`, EVERY homomorphism `ψ : (ZMod (q ^ e))ˣ →* G` kills
`ker (ZMod.unitsMap (q ^ (v_q(|G|) + 2) ∣ q ^ e))`! -/
theorem wild_units_ker_le {G : Type*} [Group G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {e : ℕ}
    (he : (Fintype.card G).factorization q + 2 ≤ e)
    (ψ : (ZMod (q ^ e))ˣ →* G) :
    (ZMod.unitsMap (Nat.pow_dvd_pow q he)).ker ≤ ψ.ker := by
  set v := (Fintype.card G).factorization q
  have : NeZero (q ^ e) := ⟨pow_ne_zero e hq.ne_zero⟩
  have : NeZero (q ^ (v + 2)) := ⟨pow_ne_zero (v + 2) hq.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  intro x hx
  rw [MonoidHom.mem_ker] at hx ⊢
  -- `x ≡ 1 (mod q^(v+2))` ⇒ lift `x.val` to `ℤ` and extract a `q^v`-th root `z ≡ 1 (mod q^2)`.
  have hx_cast : ((x.val.val : ℤ) : ZMod (q ^ (v + 2))) = 1 := by
    have h1 := congrArg Units.val hx
    simpa [ZMod.unitsMap_val] using h1
  have hx_dvd : (q : ℤ) ^ (v + 2) ∣ (x.val.val : ℤ) - 1 := by
    have h0 : (((x.val.val : ℤ) - 1 : ℤ) : ZMod (q ^ (v + 2))) = 0 := by
      rw [Int.cast_sub, Int.cast_one, hx_cast, sub_self]
    simpa [Int.cast_pow, Int.cast_natCast] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  obtain ⟨z, hz_2, hz_e⟩ := exists_qpow_root_mod_pow hq e v (x.val.val : ℤ) hx_dvd
  -- `z` defines a unit `zu ∈ (ZMod (q^e))ˣ` with `zu ≡ 1 (mod q)` and `zu ^ (q^v) = x`.
  have hz_mod_q : ((z : ZMod q)) = 1 := by
    have hq_dvd : (q : ℤ) ∣ z - 1 := by
      have h1 : (q : ℤ) ^ 1 ∣ (q : ℤ) ^ 2 := pow_dvd_pow (q : ℤ) (by norm_num)
      rw [pow_one] at h1
      exact h1.trans hz_2
    have h0 : ((z - 1 : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq_dvd
    rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at h0
    exact h0
  have hz_unit : IsUnit (z : ZMod (q ^ e)) := by
    have : Fact (1 < q) := ⟨hq.one_lt⟩
    have hcop_q : ¬ (q : ℤ) ∣ z := by
      intro hd
      have h0 : (z : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      rw [hz_mod_q] at h0
      exact one_ne_zero h0
    have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hcop : IsCoprime z ((q : ℤ) ^ e) :=
      (hprimeZ.coprime_iff_not_dvd.mpr hcop_q).symm.pow_right
    rcases hcop with ⟨a, b, hab⟩
    refine isUnit_iff_exists_inv.mpr ⟨(a : ZMod (q ^ e)), ?_⟩
    have hcast := congrArg (Int.cast (R := ZMod (q ^ e))) hab
    have hqe0 : (((q : ℤ) ^ e : ℤ) : ZMod (q ^ e)) = 0 := by
      rw [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow, ZMod.natCast_self]
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, hqe0, mul_zero, add_zero, Int.cast_one] at hcast
    rwa [mul_comm]
  let zu : (ZMod (q ^ e))ˣ := hz_unit.unit
  have hzu_pow : zu ^ (q ^ v) = x := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change (z : ZMod (q ^ e)) ^ (q ^ v) = (x : ZMod (q ^ e))
    have h0 : ((z ^ (q ^ v) - (x.val.val : ℤ) : ℤ) : ZMod (q ^ e)) = 0 := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ?_
      simpa [Int.cast_pow, Int.cast_natCast] using hz_e
    rw [Int.cast_sub, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at h0
    exact h0
  -- `zu ∈ ker (ZMod.unitsMap (q ∣ q^e))`, which has order `q ^ (e - 1)`.
  have hzu_ker : zu ∈ (ZMod.unitsMap (dvd_pow_self q (by omega : e ≠ 0))).ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    rw [ZMod.unitsMap_val, Units.val_one]
    change ZMod.castHom (dvd_pow_self q (by omega : e ≠ 0)) (ZMod q) (z : ZMod (q ^ e)) = 1
    rw [map_intCast]
    exact hz_mod_q
  -- Write `Fintype.card G = q ^ v * m'` with `Nat.Coprime q m'`.
  set m' := Fintype.card G / q ^ v
  have hG_mul : q ^ v * m' = Fintype.card G := Nat.mul_div_cancel' (Nat.ordProj_dvd _ q)
  have hm'_cop : Nat.Coprime m' (q ^ (e - 1)) := by
    have hndvd : ¬ q ∣ m' := Nat.not_dvd_ordCompl hq (Fintype.card_pos.ne')
    exact (hq.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (e - 1)
  -- Order of `ker (unitsMap (q ∣ q^e))` is `q ^ (e - 1)`, so `zu ^ (q ^ (e - 1)) = 1`.
  have hzu_ord : zu ^ (q ^ (e - 1)) = 1 := by
    set f := ZMod.unitsMap (dvd_pow_self q (by omega : e ≠ 0))
    have hcard_mul : Nat.card f.ker * Nat.card (ZMod q)ˣ = Nat.card (ZMod (q ^ e))ˣ := by
      have h1 := Subgroup.card_mul_index f.ker
      have hidx : f.ker.index = Nat.card (ZMod q)ˣ := by
        rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f
          (ZMod.unitsMap_surjective _)).toEquiv, Subgroup.index_eq_card]
      rw [hidx] at h1
      exact h1
    have hcard_mul' : Nat.card f.ker * q.totient = (q ^ e).totient := by
      simpa only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using hcard_mul
    rw [Nat.totient_prime_pow hq (by omega), Nat.totient_prime hq, mul_comm (q ^ (e - 1))] at hcard_mul'
    have hker_card : Nat.card f.ker = q ^ (e - 1) :=
      Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq.one_lt) (by linarith)
    have h := pow_card_eq_one' (x := (⟨zu, hzu_ker⟩ : f.ker))
    rw [hker_card] at h
    exact congrArg Subtype.val h
  -- Since `gcd(m', q^(e-1)) = 1`, `m'` has an inverse `u` mod `q^(e-1)`!
  have : NeZero (q ^ (e - 1)) := ⟨pow_ne_zero (e - 1) hq.ne_zero⟩
  let u : ℕ := ((ZMod.unitOfCoprime m' hm'_cop)⁻¹ : (ZMod (q ^ (e - 1)))ˣ).val.val
  have hmod_u : (m' * u) % (q ^ (e - 1)) = 1 % (q ^ (e - 1)) := by
    have hcong : ((m' * u : ℕ) : ZMod (q ^ (e - 1))) = (1 : ZMod (q ^ (e - 1))) := by
      rw [Nat.cast_mul, ← ZMod.coe_unitOfCoprime m' hm'_cop]
      change (((ZMod.unitOfCoprime m' hm'_cop : (ZMod (q ^ (e - 1)))ˣ) : ZMod (q ^ (e - 1))) *
        (((ZMod.unitOfCoprime m' hm'_cop)⁻¹ : (ZMod (q ^ (e - 1)))ˣ) : ZMod (q ^ (e - 1))).val) = 1
      rw [ZMod.natCast_zmod_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact (ZMod.natCast_eq_natCast_iff' (m' * u) 1 (q ^ (e - 1))).mp (by simpa using hcong)
  have hzu_eq : (zu ^ u) ^ m' = zu := by
    rw [← pow_mul, mul_comm u m']
    have hdiv := Nat.div_add_mod (m' * u) (q ^ (e - 1))
    rw [← hdiv, pow_add, pow_mul, hzu_ord, one_pow, one_mul, hmod_u]
    have h1 := Nat.div_add_mod 1 (q ^ (e - 1))
    conv_rhs => rw [← pow_one zu, ← h1, pow_add, pow_mul, hzu_ord, one_pow, one_mul]
  have hx_G : x = (zu ^ u) ^ Fintype.card G := by
    calc
      x = zu ^ (q ^ v) := hzu_pow.symm
      _ = ((zu ^ u) ^ m') ^ (q ^ v) := by rw [hzu_eq]
      _ = (zu ^ u) ^ Fintype.card G := by rw [← pow_mul, mul_comm m', hG_mul]
  rw [hx_G, map_pow, pow_card_eq_one]

/-! ## 4. Cyclic generator bijection on `(ZMod q)ˣ` for any prime `q` -/

/-- A chosen cyclic generator of `(ZMod q)ˣ` for any prime `q`. -/
def primeUnitGen (q : Nat.Primes) : (ZMod q.val)ˣ :=
  haveI : Fact q.val.Prime := ⟨q.property⟩
  (IsCyclic.exists_generator (α := (ZMod q.val)ˣ)).choose

lemma primeUnitGen_mem_zpowers (q : Nat.Primes) (x : (ZMod q.val)ˣ) :
    x ∈ Subgroup.zpowers (primeUnitGen q) := by
  have : Fact q.val.Prime := ⟨q.property⟩
  exact (IsCyclic.exists_generator (α := (ZMod q.val)ˣ)).choose_spec x

lemma orderOf_primeUnitGen (q : Nat.Primes) :
    orderOf (primeUnitGen q) = q.val - 1 := by
  have : Fact q.val.Prime := ⟨q.property⟩
  have htop : Subgroup.zpowers (primeUnitGen q) = ⊤ :=
    eq_top_iff.mpr fun x _ => primeUnitGen_mem_zpowers q x
  have hc := congrArg (fun S : Subgroup (ZMod q.val)ˣ => Nat.card S) htop
  rw [Nat.card_zpowers, Subgroup.card_top, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime q.property] at hc
  exact hc

lemma zpowersHom_primeUnitGen_surjective (q : Nat.Primes) :
    Function.Surjective (zpowersHom (ZMod q.val)ˣ (primeUnitGen q)) := fun x => by
  obtain ⟨k, hk⟩ := primeUnitGen_mem_zpowers q x
  exact ⟨Multiplicative.ofAdd k, hk⟩

/-- Evaluation at `primeUnitGen q` identifies `((ZMod q)ˣ →* G)` with `{g : G | orderOf g ∣ q - 1}`. -/
def primeHomEquiv (G : Type*) [Group G] [Fintype G] (q : Nat.Primes) :
    ((ZMod q.val)ˣ →* G) ≃ {g : G // orderOf g ∣ q.val - 1} where
  toFun ψ := ⟨ψ (primeUnitGen q), by
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [← map_pow, ← orderOf_primeUnitGen q, pow_orderOf_eq_one, map_one]⟩
  invFun g := by
    let p : Multiplicative ℤ →* (ZMod q.val)ˣ := zpowersHom (ZMod q.val)ˣ (primeUnitGen q)
    let r : Multiplicative ℤ →* G := zpowersHom G g.1
    have hker : p.ker ≤ r.ker := by
      intro k hk
      rw [MonoidHom.mem_ker] at hk ⊢
      change g.1 ^ (Multiplicative.toAdd k) = 1
      have h1 : (primeUnitGen q) ^ (Multiplicative.toAdd k) = 1 := hk
      have hdvd : ((q.val - 1 : ℕ) : ℤ) ∣ Multiplicative.toAdd k := by
        rw [← orderOf_primeUnitGen q]
        exact orderOf_dvd_iff_zpow_eq_one.mpr h1
      exact orderOf_dvd_iff_zpow_eq_one.mp ((Int.ofNat_dvd.mpr g.2).trans hdvd)
    exact (QuotientGroup.lift p.ker r hker).comp
      (QuotientGroup.quotientKerEquivOfSurjective p (zpowersHom_primeUnitGen_surjective q)).symm.toMonoidHom
  left_inv ψ := by
    ext x
    obtain ⟨k, rfl⟩ := primeUnitGen_mem_zpowers q x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective
        (zpowersHom (ZMod q.val)ˣ (primeUnitGen q)) (zpowersHom_primeUnitGen_surjective q)).symm
        ((primeUnitGen q) ^ k) = QuotientGroup.mk (Multiplicative.ofAdd k) :=
      (QuotientGroup.quotientKerEquivOfSurjective
        (zpowersHom (ZMod q.val)ˣ (primeUnitGen q)) (zpowersHom_primeUnitGen_surjective q)).symm_apply_apply
        (QuotientGroup.mk (Multiplicative.ofAdd k))
    rw [h1]
    change (ψ (primeUnitGen q)) ^ k = ψ ((primeUnitGen q) ^ k)
    rw [map_zpow]
  right_inv g := by
    apply Subtype.ext
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective
        (zpowersHom (ZMod q.val)ˣ (primeUnitGen q)) (zpowersHom_primeUnitGen_surjective q)).symm
        (primeUnitGen q) = QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ)) := by
      have h0 := (QuotientGroup.quotientKerEquivOfSurjective
        (zpowersHom (ZMod q.val)ˣ (primeUnitGen q)) (zpowersHom_primeUnitGen_surjective q)).symm_apply_apply
        (QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ)))
      have hval : (QuotientGroup.quotientKerEquivOfSurjective
        (zpowersHom (ZMod q.val)ˣ (primeUnitGen q)) (zpowersHom_primeUnitGen_surjective q))
        (QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ))) = primeUnitGen q := zpow_one _
      rwa [hval] at h0
    rw [h1]
    exact zpow_one g.1

@[simp]
lemma primeHomEquiv_apply {G : Type*} [Group G] [Fintype G] (q : Nat.Primes)
    (ψ : (ZMod q.val)ˣ →* G) :
    (primeHomEquiv G q ψ).1 = ψ (primeUnitGen q) :=
  rfl

lemma primeHom_range_eq_zpowers {G : Type*} [Group G] [Fintype G] (q : Nat.Primes)
    (ψ : (ZMod q.val)ˣ →* G) :
    ψ.range = Subgroup.zpowers (ψ (primeUnitGen q)) := by
  ext y
  simp only [MonoidHom.mem_range, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨k, rfl⟩ := primeUnitGen_mem_zpowers q x
    exact ⟨k, (map_zpow ψ (primeUnitGen q) k).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(primeUnitGen q) ^ k, map_zpow ψ (primeUnitGen q) k⟩

end ECPoints.Conductor

#print axioms ECPoints.Conductor.cyclModMap_continuous
#print axioms ECPoints.Conductor.cyclModMap_surjective
#print axioms ECPoints.Conductor.ker_cyclModMap_eq_fixingSubgroup
#print axioms ECPoints.Conductor.inertiaImage_eq_bot_of_not_mem
#print axioms ECPoints.Conductor.inertiaImage_eq_coord_range
#print axioms ECPoints.Conductor.tame_units_ker_le
#print axioms ECPoints.Conductor.wild_units_ker_le
#print axioms ECPoints.Conductor.primeHomEquiv
