import Bridge.ConductorCyclotomic

/-!
# Exact Cyclotomic & Inertia Maps for the Marked Conductor Sieve

Constructs the two inertia-preserving injections connecting `Statement.MarkedSpace G X`
to finite extra local choices at `S` (including wild primes and any chosen prime `p ∈ S`)
and squarefree tame conductor tuples outside `S` (definitionally aligned with
`HaarFinite.Tame.Sample`):

1. **Generating tame tuples ↪ `MarkedSpace G X`:**
   - `tameSampleToMarked`: turns any squarefree tame tuple `s : TameSample G S X` whose
     labels generate `G` into a `MarkedExt G` in `MarkedSpace G X` (with `kwConductor ≤ s.1.1`).
   - `tameSampleToMarked_injective`: injective on generating tuples.
   - `tameSampleToMarked_inertiaImage_of_mem` / `tameSampleToMarked_inertiaImage_of_not_mem`:
     exact inertia image at every rational prime `q` (`Subgroup.zpowers (s.2 q)` for `q ∣ m`,
     `⊥` for `q ∤ m`).
   - `kwConductor_tameSample_eq`: exact KW conductor equality `kwConductor (fixedField φ) = m`.

2. **`MarkedSpace G X` ↪ `ExtraChoices G S × TameSample G S X` (under Kronecker–Weber):**
   - `wildPrimes G`: primes dividing `2 * |G|`.
   - `wildMod G S := ∏ q ∈ S, q ^ (v_q(|G|) + 2)` and `ExtraChoices G S := CyclMod (wildMod G S) →* G`
     (explicitly `Fintype` for every `S : PrimeSet`, covering wild primes and any extra `p ∈ S`).
   - `markedToExtraSample`: for any `S ⊇ wildPrimes G` and `hKW`, maps `MarkedSpace G X`
     injectively (`markedToExtraSample_injective`) into `ExtraChoices G S × TameSample G S X`,
     preserving `Marked.inertiaImage` at every prime `q ∉ S` (`markedToExtraSample_inertiaImage_of_mem`,
     `markedToExtraSample_inertiaImage_of_not_mem`, `markedToExtraSample_avoid`).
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

section MarkedMaps

variable (G : Type) [CommGroup G] [Fintype G]

attribute [local instance] isGalois_fixedField

/-! ## 1. Wild primes, finite extra choices at `S`, and tame sample types -/

/-- Prime factors of `2 * |G|` (all wild primes and `2`). -/
def wildPrimes : PrimeSet :=
  (2 * Fintype.card G).primeFactors.attach.image
    fun q => (⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩ : Nat.Primes)

lemma mem_wildPrimes_iff (q : Nat.Primes) :
    q ∈ wildPrimes G ↔ q.val ∣ 2 * Fintype.card G := by
  unfold wildPrimes
  erw [Finset.mem_image]
  constructor
  · rintro ⟨r, _, hreq⟩
    have hrq : r.1 = q.val := congrArg (Subtype.val : Nat.Primes → ℕ) hreq
    rw [← hrq]
    exact Nat.dvd_of_mem_primeFactors r.2
  · intro hd
    have hne : 2 * Fintype.card G ≠ 0 := Nat.mul_ne_zero (by norm_num) Fintype.card_pos.ne'
    refine ⟨⟨q.val, Nat.mem_primeFactors.mpr ⟨q.property, hd, hne⟩⟩, Finset.mem_attach _ _,
      Subtype.ext rfl⟩

lemma not_dvd_card_of_not_mem_wildPrimes {q : Nat.Primes} (hq : q ∉ wildPrimes G) :
    ¬ q.val ∣ Fintype.card G := by
  intro hd
  exact hq ((mem_wildPrimes_iff G q).mpr (dvd_mul_of_dvd_right hd 2))

/-- Explicit positive modulus bounding the `S`-part of every `G`-conductor:
`wildMod G S := ∏ q ∈ S, q ^ (v_q(|G|) + 2)`. -/
def wildMod (S : PrimeSet) : ℕ :=
  ∏ q ∈ S, q.val ^ ((Fintype.card G).factorization q.val + 2)

omit [CommGroup G] in
lemma wildMod_pos (S : PrimeSet) : 0 < wildMod G S :=
  Finset.prod_pos fun q _ => pow_pos q.property.pos _

/-- Finite type of extra local choices at primes in `S` (wild primes and any extra `p ∈ S`). -/
abbrev ExtraChoices (S : PrimeSet) : Type :=
  CyclMod (wildMod G S) →* G

instance fintype_extraChoices (S : PrimeSet) : Fintype (ExtraChoices G S) :=
  Fintype.ofInjective (DFunLike.coe : (CyclMod (wildMod G S) →* G) → (CyclMod (wildMod G S) → G))
    DFunLike.coe_injective

/-- Squarefree conductors in `[1, ⌊X⌋₊]`. -/
def tameConductors (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter Squarefree

/-- Prime-factor subtype helper. -/
def tamePrime {m : ℕ} (q : ↥m.primeFactors) : Nat.Primes :=
  ⟨q.val, Nat.prime_of_mem_primeFactors q.property⟩

/-- Allowed nontrivial tame inertia labels outside `S`. -/
def tameLabels (S : PrimeSet) (q : Nat.Primes) : Finset G :=
  if q ∈ S then ∅ else tameInertiaElems G q

/-- Squarefree tame conductor-label sample (matches `HaarFinite.Tame.Sample G S X`). -/
abbrev TameSample (S : PrimeSet) (X : ℝ) : Type :=
  Σ m : ↥(tameConductors X), ∀ q : ↥m.val.primeFactors, ↥(tameLabels G S (tamePrime q))

/-- Predicate that a tame sample's labels generate `G`. -/
def TameSampleGenerates {S : PrimeSet} {X : ℝ} (s : TameSample G S X) : Prop :=
  Subgroup.closure (Set.range fun q : ↥s.1.1.primeFactors => (s.2 q).1) = ⊤

/-! ## 2. Factorization helpers for squarefree moduli and `CyclMod` -/

lemma factorization_eq_one_of_squarefree {m : ℕ} (hm : Squarefree m)
    {q : ℕ} (hq : q ∈ m.primeFactors) :
    m.factorization q = 1 := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hm0 : m ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
  have hge1 : 1 ≤ m.factorization q :=
    hqp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hq)
  have hle1 : m.factorization q ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ m.factorization q := by omega
    have hq2 : q * q ∣ m := by
      have : q ^ 2 ∣ m := (Nat.pow_dvd_pow q hge2).trans (Nat.ordProj_dvd m q)
      simpa [sq] using this
    exact hqp.not_isUnit (hm q hq2)
  omega

/-- Canonical isomorphism `(ZMod m)ˣ ≃* (ZMod n)ˣ` from `m = n`. -/
def unitsEqEquiv {m n : ℕ} (h : m = n) : (ZMod m)ˣ ≃* (ZMod n)ˣ := by
  subst h; exact MulEquiv.refl _

/-- Cast `(ZMod (q ^ e))ˣ ≃* (ZMod q)ˣ` when `e = 1`. -/
def unitsPowOneEquiv {q e : ℕ} (he : e = 1) : (ZMod (q ^ e))ˣ ≃* (ZMod q)ˣ :=
  unitsEqEquiv (by rw [he, pow_one])

lemma unitsEqEquiv_cyclPowMap {qp : Nat.Primes} {e₁ e₂ : ℕ} (h : e₁ = e₂) (g : GQ) :
    unitsEqEquiv (by rw [h]) (cyclPowMap qp e₁ g) = cyclPowMap qp e₂ g := by
  subst h; rfl

lemma unitsPowOneEquiv_symm_cyclPowMap {qp : Nat.Primes} {e₁ e₂ : ℕ}
    (h₁ : e₁ = 1) (h₂ : e₂ = 1) (g : GQ) :
    (unitsPowOneEquiv h₂).symm (unitsPowOneEquiv h₁ (cyclPowMap qp e₁ g)) = cyclPowMap qp e₂ g := by
  subst h₁; subst h₂; simp [unitsPowOneEquiv, unitsEqEquiv]

lemma unitsMap_eq_one_iff_of_eq {m n : ℕ} (h : m = n) (hdvd : m ∣ n) (a : (ZMod n)ˣ) :
    ZMod.unitsMap hdvd a = 1 ↔ a = 1 := by
  subst h; simp [ZMod.unitsMap_self]

lemma unitsMap_dvd_eq_one_iff {a b c : ℕ} (hab : a = b) (hbc : b ∣ c) (hac : a ∣ c)
    (x : (ZMod c)ˣ) :
    ZMod.unitsMap hac x = 1 ↔ ZMod.unitsMap hbc x = 1 := by
  subst hab; rfl

omit [Fintype G] in
/-- Any homomorphism `ψ : CyclMod f →* G` decomposes as the product of its coordinate components
`ψ_q := ψ.comp (cyclModIncl f q)`! -/
theorem cyclMod_hom_eq_prod {f : ℕ} (ψ : CyclMod f →* G) (a : CyclMod f) :
    ψ a = ∏ q : f.primeFactors, ψ (cyclModIncl f q (a q)) := by
  have ha_prod : a = ∏ q : f.primeFactors, cyclModIncl f q (a q) := by
    funext r
    rw [Finset.prod_apply]
    rw [Finset.prod_eq_single r]
    · exact (cyclModIncl_apply_self f r (a r)).symm
    · intro q _ hne
      exact cyclModIncl_apply_ne f hne.symm (a q)
    · intro hnot; exact absurd (Finset.mem_univ r) hnot
  conv_lhs => rw [ha_prod]
  exact map_prod ψ (fun q => cyclModIncl f q (a q)) Finset.univ

/-! ## 3. Map 1: Generating `TameSample G S X` ↪ `MarkedSpace G X` -/

/-- Build the homomorphism `CyclMod m →* G` from a tame sample `s : TameSample G S X`. -/
def tameSampleHom {S : PrimeSet} {X : ℝ} (s : TameSample G S X) :
    CyclMod s.1.1 →* G where
  toFun a :=
    ∏ q : ↥s.1.1.primeFactors,
      let qp := tamePrime q
      have hm_sq : Squarefree s.1.1 := (Finset.mem_filter.mp s.1.2).2
      have hfac1 : s.1.1.factorization q.1 = 1 := factorization_eq_one_of_squarefree hm_sq q.2
      have hmem : (s.2 q).1 ∈ tameInertiaElems G qp := by
        have h := (s.2 q).2
        unfold tameLabels at h
        split_ifs at h with hqS
        · exact absurd h (Finset.notMem_empty _)
        · exact h
      have hord : orderOf (s.2 q).1 ∣ qp.val - 1 := (Finset.mem_filter.mp hmem).2.2
      (primeHomEquiv G qp).symm ⟨(s.2 q).1, hord⟩ (unitsPowOneEquiv hfac1 (a q))
  map_one' := by
    refine Finset.prod_eq_one fun q _ => ?_
    simp only [Pi.one_apply]
    exact (congrArg _ (map_one _)).trans (map_one _)
  map_mul' a b := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    simp only [Pi.mul_apply]
    exact (congrArg _ (map_mul _ _ _)).trans (map_mul _ _ _)

/-- Value of `tameSampleHom s` on a coordinate inclusion `cyclModIncl s.1.1 q x`. -/
lemma tameSampleHom_incl {S : PrimeSet} {X : ℝ} (s : TameSample G S X)
    (q : ↥s.1.1.primeFactors) (x : (ZMod (q.1 ^ s.1.1.factorization q.1))ˣ) :
    let qp := tamePrime q
    have hm_sq : Squarefree s.1.1 := (Finset.mem_filter.mp s.1.2).2
    have hfac1 : s.1.1.factorization q.1 = 1 := factorization_eq_one_of_squarefree hm_sq q.2
    have hmem : (s.2 q).1 ∈ tameInertiaElems G qp := by
      have h := (s.2 q).2
      unfold tameLabels at h
      split_ifs at h with hqS
      · exact absurd h (Finset.notMem_empty _)
      · exact h
    tameSampleHom G s (cyclModIncl s.1.1 q x) =
      (primeHomEquiv G qp).symm ⟨(s.2 q).1, (Finset.mem_filter.mp hmem).2.2⟩
        (unitsPowOneEquiv hfac1 x) := by
  intro qp hm_sq hfac1 hmem
  unfold tameSampleHom
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Finset.prod_eq_single q]
  · rw [cyclModIncl_apply_self]
  · intro r _ hne
    rw [cyclModIncl_apply_ne s.1.1 hne]
    exact (congrArg _ (map_one _)).trans (map_one _)
  · intro hnot; exact absurd (Finset.mem_univ q) hnot

/-- Exact range of the `q`-th coordinate component of `tameSampleHom s`. -/
lemma tameSampleHom_coord_range {S : PrimeSet} {X : ℝ} (s : TameSample G S X)
    (q : ↥s.1.1.primeFactors) :
    ((tameSampleHom G s).comp (cyclModIncl s.1.1 q)).range = Subgroup.zpowers (s.2 q).1 := by
  let qp := tamePrime q
  have hm_sq : Squarefree s.1.1 := (Finset.mem_filter.mp s.1.2).2
  have hfac1 : s.1.1.factorization q.1 = 1 := factorization_eq_one_of_squarefree hm_sq q.2
  have hmem : (s.2 q).1 ∈ tameInertiaElems G qp := by
    have h := (s.2 q).2
    unfold tameLabels at h
    split_ifs at h with hqS
    · exact absurd h (Finset.notMem_empty _)
    · exact h
  let hord : orderOf (s.2 q).1 ∣ qp.val - 1 := (Finset.mem_filter.mp hmem).2.2
  let ψq : (ZMod qp.val)ˣ →* G := (primeHomEquiv G qp).symm ⟨(s.2 q).1, hord⟩
  have hψq_range : ψq.range = Subgroup.zpowers (s.2 q).1 := by
    rw [primeHom_range_eq_zpowers qp ψq]
    have hev : ψq (primeUnitGen qp) = (s.2 q).1 :=
      congrArg Subtype.val ((primeHomEquiv G qp).apply_symm_apply ⟨(s.2 q).1, hord⟩)
    rw [hev]
  rw [← hψq_range]
  ext y
  simp only [MonoidHom.mem_range, MonoidHom.comp_apply]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨unitsPowOneEquiv hfac1 x, (tameSampleHom_incl G s q x).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨(unitsPowOneEquiv hfac1).symm u, ?_⟩
    rw [tameSampleHom_incl G s q]
    change ψq (unitsPowOneEquiv hfac1 ((unitsPowOneEquiv hfac1).symm u)) = ψq u
    rw [MulEquiv.apply_symm_apply]

/-- A generating tame sample produces a surjective homomorphism `CyclMod s.1.1 →* G`. -/
theorem tameSampleHom_surjective {S : PrimeSet} {X : ℝ} (s : TameSample G S X)
    (hgen : TameSampleGenerates G s) :
    Function.Surjective (tameSampleHom G s) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
  rintro g ⟨q, rfl⟩
  have hmem : (s.2 q).1 ∈ ((tameSampleHom G s).comp (cyclModIncl s.1.1 q)).range := by
    rw [tameSampleHom_coord_range G s q]
    exact Subgroup.mem_zpowers _
  rcases hmem with ⟨x, hx⟩
  exact ⟨cyclModIncl s.1.1 q x, hx⟩

/-- **Map 1:** Generating `TameSample G S X` → `MarkedExt G`. -/
def tameSampleToMarked {S : PrimeSet} {X : ℝ} (s : TameSample G S X)
    (hgen : TameSampleGenerates G s) : MarkedExt G :=
  cyclModToMarked (tameSampleHom G s) (tameSampleHom_surjective G s hgen)

lemma tameSample_pos {S : PrimeSet} {X : ℝ} (s : TameSample G S X) : 0 < s.1.1 :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp s.1.2).1).1

lemma tameSample_le {S : PrimeSet} {X : ℝ} (s : TameSample G S X) : (s.1.1 : ℝ) ≤ X := by
  have hmem := Finset.mem_Icc.mp (Finset.mem_filter.mp s.1.2).1
  have hX0 : 0 ≤ X := by
    by_contra hlt
    have hfl : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega
  exact (Nat.cast_le.mpr hmem.2).trans (Nat.floor_le hX0)

/-- `tameSampleToMarked s hgen` lands in `MarkedSpace G X`! -/
theorem tameSampleToMarked_mem_markedSpace {S : PrimeSet} {X : ℝ} (s : TameSample G S X)
    (hgen : TameSampleGenerates G s) :
    tameSampleToMarked G s hgen ∈ MarkedSpace G X := by
  show (kwConductor (fixedField (tameSampleToMarked G s hgen)) : ℝ) ≤ X
  have hle : kwConductor (fixedField (tameSampleToMarked G s hgen)) ≤ s.1.1 :=
    kwConductor_cyclModToMarked_le (tameSample_pos G s) (tameSampleHom G s)
      (tameSampleHom_surjective G s hgen)
  exact (Nat.cast_le.mpr hle).trans (tameSample_le G s)

/-- Helper: `markedToCyclMod` recovers `tameSampleHom G s`. -/
lemma markedToCyclMod_tameSampleToMarked {S : PrimeSet} {X : ℝ} (s : TameSample G S X)
    (hgen : TameSampleGenerates G s) :
    markedToCyclMod (tameSample_pos G s) (tameSampleToMarked G s hgen)
      (fixedField_cyclModToMarked_le (tameSample_pos G s) (tameSampleHom G s)
        (tameSampleHom_surjective G s hgen)) = tameSampleHom G s := by
  apply MonoidHom.ext
  intro a
  obtain ⟨g, rfl⟩ := cyclModMap_surjective s.1.1 a
  exact markedToCyclMod_comp (tameSample_pos G s) (tameSampleToMarked G s hgen) _ g

/-- **Exact inertia preservation (ramified primes):** for `q ∣ m`,
`Marked.inertiaImage (galEquiv (tameSampleToMarked s hgen)) (tamePrime q) = Subgroup.zpowers (s.2 q)`. -/
theorem tameSampleToMarked_inertiaImage_of_mem {S : PrimeSet} {X : ℝ} (s : TameSample G S X)
    (hgen : TameSampleGenerates G s) (q : ↥s.1.1.primeFactors) :
    Marked.inertiaImage (galEquiv (tameSampleToMarked G s hgen)) (tamePrime q) =
      Subgroup.zpowers (s.2 q).1 := by
  change Marked.inertiaImage (galEquiv (tameSampleToMarked G s hgen))
      ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩ = Subgroup.zpowers (s.2 q).1
  rw [inertiaImage_eq_coord_range (tameSample_pos G s) (tameSampleToMarked G s hgen)
        (fixedField_cyclModToMarked_le (tameSample_pos G s) (tameSampleHom G s)
          (tameSampleHom_surjective G s hgen)) q,
      markedToCyclMod_tameSampleToMarked G s hgen,
      tameSampleHom_coord_range G s q]

/-- **Exact inertia preservation (unramified primes):** for `q ∤ m`,
`Marked.inertiaImage (galEquiv (tameSampleToMarked s hgen)) q = ⊥`. -/
theorem tameSampleToMarked_inertiaImage_of_not_mem {S : PrimeSet} {X : ℝ} (s : TameSample G S X)
    (hgen : TameSampleGenerates G s) {q : Nat.Primes} (hq : q.val ∉ s.1.1.primeFactors) :
    Marked.inertiaImage (galEquiv (tameSampleToMarked G s hgen)) q = ⊥ :=
  inertiaImage_eq_bot_of_not_mem (tameSample_pos G s) (tameSampleToMarked G s hgen)
    (fixedField_cyclModToMarked_le (tameSample_pos G s) (tameSampleHom G s)
      (tameSampleHom_surjective G s hgen)) hq

/-- **Exact KW conductor equality for `tameSampleToMarked s hgen`:**
`kwConductor (fixedField (tameSampleToMarked s hgen)) = s.1.1`! -/
theorem kwConductor_tameSample_eq {S : PrimeSet} {X : ℝ} (s : TameSample G S X)
    (hgen : TameSampleGenerates G s) :
    kwConductor (fixedField (tameSampleToMarked G s hgen)) = s.1.1 := by
  set φ := tameSampleToMarked G s hgen
  have hle : kwConductor (fixedField φ) ≤ s.1.1 :=
    kwConductor_cyclModToMarked_le (tameSample_pos G s) (tameSampleHom G s)
      (tameSampleHom_surjective G s hgen)
  -- Every prime `q ∣ s.1.1` has nontrivial inertia in `φ`, hence MUST divide `f := kwConductor (fixedField φ)`.
  have hne : ({f : ℕ | 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f}).Nonempty :=
    ⟨s.1.1, tameSample_pos G s, fixedField_cyclModToMarked_le (tameSample_pos G s)
      (tameSampleHom G s) (tameSampleHom_surjective G s hgen)⟩
  set f := kwConductor (fixedField φ)
  have hf_mem : 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f := Nat.sInf_mem hne
  have hm_dvd_f : s.1.1 ∣ f := by
    have hm_sq : Squarefree s.1.1 := (Finset.mem_filter.mp s.1.2).2
    have hm_prod : ∏ q ∈ s.1.1.primeFactors, q = s.1.1 := by
      have h1 := Nat.prod_factorization_pow_eq_self (tameSample_pos G s).ne'
      rw [Finsupp.prod, Nat.support_factorization] at h1
      conv_rhs => rw [← h1]
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [factorization_eq_one_of_squarefree hm_sq hq, pow_one]
    rw [← hm_prod]
    refine Finset.prod_primes_dvd _ (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime) fun q hq => ?_
    by_contra hndvd
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hnot_mem : q ∉ f.primeFactors := fun h => hndvd (Nat.dvd_of_mem_primeFactors h)
    have hbot : Marked.inertiaImage (galEquiv φ) ⟨q, hqp⟩ = ⊥ :=
      inertiaImage_eq_bot_of_not_mem hf_mem.1 φ hf_mem.2 hnot_mem
    have hz : Marked.inertiaImage (galEquiv φ) ⟨q, hqp⟩ = Subgroup.zpowers (s.2 ⟨q, hq⟩).1 :=
      tameSampleToMarked_inertiaImage_of_mem G s hgen ⟨q, hq⟩
    rw [hbot] at hz
    have hmem_tame : (s.2 ⟨q, hq⟩).1 ∈ tameInertiaElems G ⟨q, hqp⟩ := by
      have h := (s.2 ⟨q, hq⟩).2
      unfold tameLabels at h
      split_ifs at h with hqS
      · exact absurd h (Finset.notMem_empty _)
      · exact h
    have hne1 : (s.2 ⟨q, hq⟩).1 ≠ 1 := (Finset.mem_filter.mp hmem_tame).2.1
    have h1 : (s.2 ⟨q, hq⟩).1 ∈ (⊥ : Subgroup G) := hz ▸ Subgroup.mem_zpowers _
    exact hne1 (Subgroup.mem_bot.mp h1)
  exact le_antisymm hle (Nat.le_of_dvd hf_mem.1 hm_dvd_f)

/-- **Injectivity of Map 1:** `(s, hgen) ↦ tameSampleToMarked s hgen` is injective on
generating tuples! -/
theorem tameSampleToMarked_injective {S : PrimeSet} {X : ℝ} :
    Function.Injective (fun p : {s : TameSample G S X // TameSampleGenerates G s} =>
      tameSampleToMarked G p.1 p.2) := by
  rintro ⟨s₁, h1⟩ ⟨s₂, h2⟩ heq
  dsimp only at heq
  apply Subtype.ext
  -- Step 1: `s₁.1 = s₂.1` immediately from `kwConductor_tameSample_eq`!
  have hm_eq : s₁.1 = s₂.1 := by
    apply Subtype.ext
    rw [← kwConductor_tameSample_eq G s₁ h1, ← kwConductor_tameSample_eq G s₂ h2, heq]
  -- Step 2: With `s₁.1 = s₂.1`, `tameSampleHom G s₁ = tameSampleHom G s₂`, hence labels agree!
  rcases s₁ with ⟨m₁, l₁⟩
  rcases s₂ with ⟨m₂, l₂⟩
  dsimp only at hm_eq heq
  subst hm_eq
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext q
  apply Subtype.ext
  have hhom_eq : tameSampleHom G ⟨m₁, l₁⟩ = tameSampleHom G ⟨m₁, l₂⟩ := by
    apply MonoidHom.ext
    intro a
    obtain ⟨g, rfl⟩ := cyclModMap_surjective m₁.1 a
    exact congrArg (fun φ : MarkedExt G => φ.1 g) heq
  have hm_sq : Squarefree m₁.1 := (Finset.mem_filter.mp m₁.2).2
  have hfac1 : m₁.1.factorization q.1 = 1 := factorization_eq_one_of_squarefree hm_sq q.2
  let qp := tamePrime q
  let x := (unitsPowOneEquiv hfac1).symm (primeUnitGen qp)
  have hx := congrArg (fun ψ : CyclMod m₁.1 →* G => ψ (cyclModIncl m₁.1 q x)) hhom_eq
  rw [tameSampleHom_incl G ⟨m₁, l₁⟩ q x, tameSampleHom_incl G ⟨m₁, l₂⟩ q x] at hx
  have hunit : unitsPowOneEquiv hfac1 x = primeUnitGen qp := MulEquiv.apply_symm_apply _ _
  have hmem1 : (l₁ q).1 ∈ tameInertiaElems G qp := by
    have h := (l₁ q).2; unfold tameLabels at h
    split_ifs at h with hqS
    · exact absurd h (Finset.notMem_empty _)
    · exact h
  have hmem2 : (l₂ q).1 ∈ tameInertiaElems G qp := by
    have h := (l₂ q).2; unfold tameLabels at h
    split_ifs at h with hqS
    · exact absurd h (Finset.notMem_empty _)
    · exact h
  have hord1 : orderOf (l₁ q).1 ∣ qp.val - 1 := (Finset.mem_filter.mp hmem1).2.2
  have hord2 : orderOf (l₂ q).1 ∣ qp.val - 1 := (Finset.mem_filter.mp hmem2).2.2
  have h1' : (primeHomEquiv G qp).symm ⟨(l₁ q).1, hord1⟩ (unitsPowOneEquiv hfac1 x) = (l₁ q).1 := by
    rw [hunit]
    exact congrArg Subtype.val ((primeHomEquiv G qp).apply_symm_apply ⟨(l₁ q).1, hord1⟩)
  have h2' : (primeHomEquiv G qp).symm ⟨(l₂ q).1, hord2⟩ (unitsPowOneEquiv hfac1 x) = (l₂ q).1 := by
    rw [hunit]
    exact congrArg Subtype.val ((primeHomEquiv G qp).apply_symm_apply ⟨(l₂ q).1, hord2⟩)
  exact h1'.symm.trans (hx.trans h2')

/-! ## 4. KW Conductor Structure (tame squarefreeness, wild exponent bound, nontriviality) -/

/-- If `f = kwConductor (fixedField φ) > 0`, then for every prime `q ∈ f.primeFactors`:
1. The `q`-coordinate hom `ψ_q` is nontrivial.
2. If `q ∉ wildPrimes G`, then `f.factorization q = 1`.
3. For ALL `q ∈ f.primeFactors`, `f.factorization q ≤ (Fintype.card G).factorization q + 2`. -/
lemma kwConductor_prime_properties
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (φ : MarkedExt G) :
    let f := kwConductor (fixedField φ)
    let hf : 0 < f := (Nat.sInf_mem (hKW φ)).1
    let hle : fixedField φ ≤ cyclotomicSubfield f := (Nat.sInf_mem (hKW φ)).2
    let ψ := markedToCyclMod hf φ hle
    (∀ q : f.primeFactors, ψ.comp (cyclModIncl f q) ≠ 1) ∧
    (∀ q : f.primeFactors, tamePrime q ∉ wildPrimes G → f.factorization q.1 = 1) ∧
    (∀ q : f.primeFactors, f.factorization q.1 ≤ (Fintype.card G).factorization q.1 + 2) := by
  intro f hf hle ψ
  have hmin : ∀ d : ℕ, 0 < d → fixedField φ ≤ cyclotomicSubfield d → f ≤ d :=
    fun d hd h => Nat.sInf_le ⟨hd, h⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Nontriviality at every `q ∈ f.primeFactors`: else `φ` factors through `f / q ^ v_q(f) < f`.
    intro q htriv
    have hqp : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    have hqe_dvd : q.1 ^ f.factorization q.1 ∣ f := Nat.ordProj_dvd f q.1
    set d := f / q.1 ^ f.factorization q.1
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hf hqe_dvd) (pow_pos hqp.pos _)
    have hdf : d ∣ f := Nat.div_dvd_of_dvd hqe_dvd
    have he_pos : 0 < f.factorization q.1 :=
      hqp.factorization_pos_of_dvd hf.ne' (Nat.dvd_of_mem_primeFactors q.2)
    have hd_lt : d < f := Nat.div_lt_self hf (one_lt_pow₀ hqp.one_lt he_pos.ne')
    have hker : (cyclModProj hd_pos hf hdf).ker ≤ ψ.ker := by
      intro a ha
      rw [MonoidHom.mem_ker] at ha ⊢
      rw [cyclMod_hom_eq_prod G ψ a]
      refine Finset.prod_eq_one fun r _ => ?_
      by_cases hrq : r = q
      · subst hrq
        change (ψ.comp (cyclModIncl f r)) (a r) = 1
        rw [htriv]; rfl
      · -- For `r ≠ q`, `d.factorization r = f.factorization r`, so `a r = 1` from `ha`!
        have hrp : r.1.Prime := Nat.prime_of_mem_primeFactors r.2
        have hrd_dvd : r.1 ∣ d := by
          have hr_f : r.1 ∣ f := Nat.dvd_of_mem_primeFactors r.2
          have hcop : Nat.Coprime r.1 (q.1 ^ f.factorization q.1) :=
            (hrp.coprime_iff_not_dvd.mpr fun h => hrq (Subtype.ext
              ((Nat.prime_dvd_prime_iff_eq hrp hqp).mp h))).pow_right _
          have hmul : q.1 ^ f.factorization q.1 * d = f := Nat.mul_div_cancel' hqe_dvd
          exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hr_f)
        have hr_d : r.1 ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hrp, hrd_dvd, hd_pos.ne'⟩
        have hfac_eq : d.factorization r.1 = f.factorization r.1 := by
          have hmul : q.1 ^ f.factorization q.1 * d = f := Nat.mul_div_cancel' hqe_dvd
          have hq_ne_r : q.1 ≠ r.1 := fun h => hrq (Subtype.ext h.symm)
          have h := congrArg (fun n => n.factorization r.1) hmul
          rw [Nat.factorization_mul (pow_ne_zero _ hqp.ne_zero) hd_pos.ne',
              Finsupp.add_apply, hqp.factorization_pow, Finsupp.single_eq_of_ne hq_ne_r.symm,
              zero_add] at h
          exact h
        have har1 : cyclModProj hd_pos hf hdf a ⟨r.1, hr_d⟩ = 1 := congrFun ha ⟨r.1, hr_d⟩
        have ha_r_eq1 : a r = 1 :=
          (unitsMap_eq_one_iff_of_eq (congrArg (r.1 ^ ·) hfac_eq) _ (a r)).mp har1
        rw [ha_r_eq1, map_one, map_one]
    have hle_d : fixedField φ ≤ cyclotomicSubfield d :=
      fixedField_le_cyclotomic_of_factors hd_pos hf hdf φ hle hker
    exact absurd (hmin d hd_pos hle_d) (not_le.mpr hd_lt)
  · -- (2) Tame prime `q ∉ wildPrimes G`: `f.factorization q = 1` via `tame_units_ker_le`.
    intro q hq_wild
    have hqp : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    have hndvd : ¬ q.1 ∣ Fintype.card G := not_dvd_card_of_not_mem_wildPrimes G hq_wild
    set e := f.factorization q.1
    have he1 : 1 ≤ e := hqp.factorization_pos_of_dvd hf.ne' (Nat.dvd_of_mem_primeFactors q.2)
    by_contra hne1
    have he2 : 2 ≤ e := by omega
    -- Set `d = f / q ^ (e - 1) < f`, so `d.factorization q = 1`.
    have hqe1_dvd : q.1 ^ (e - 1) ∣ f := (Nat.pow_dvd_pow q.1 (by omega : e - 1 ≤ e)).trans
      (Nat.ordProj_dvd f q.1)
    set d := f / q.1 ^ (e - 1)
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hf hqe1_dvd) (pow_pos hqp.pos _)
    have hdf : d ∣ f := Nat.div_dvd_of_dvd hqe1_dvd
    have hd_lt : d < f := Nat.div_lt_self hf (one_lt_pow₀ hqp.one_lt (by omega))
    have hfac_d_q : d.factorization q.1 = 1 := by
      have hmul : q.1 ^ (e - 1) * d = f := Nat.mul_div_cancel' hqe1_dvd
      have h := congrArg (fun n => n.factorization q.1) hmul
      rw [Nat.factorization_mul (pow_ne_zero _ hqp.ne_zero) hd_pos.ne', Finsupp.add_apply,
          hqp.factorization_pow, Finsupp.single_eq_same] at h
      omega
    have hker : (cyclModProj hd_pos hf hdf).ker ≤ ψ.ker := by
      intro a ha
      rw [MonoidHom.mem_ker] at ha ⊢
      rw [cyclMod_hom_eq_prod G ψ a]
      refine Finset.prod_eq_one fun r _ => ?_
      by_cases hrq : r = q
      · subst hrq
        have hq_d : r.1 ∈ d.primeFactors := by
          refine Nat.mem_primeFactors.mpr ⟨hqp, ?_, hd_pos.ne'⟩
          exact (hqp.dvd_iff_one_le_factorization hd_pos.ne').mpr (by omega)
        have haq1 : cyclModProj hd_pos hf hdf a ⟨r.1, hq_d⟩ = 1 := congrFun ha ⟨r.1, hq_d⟩
        have hmem_ker : a r ∈ (ZMod.unitsMap (dvd_pow_self r.1 (by omega : e ≠ 0))).ker := by
          rw [MonoidHom.mem_ker]
          have hpow1 : r.1 ^ d.factorization r.1 = r.1 := by rw [hfac_d_q, pow_one]
          exact (unitsMap_dvd_eq_one_iff hpow1 (dvd_pow_self r.1 (by omega : e ≠ 0)) _ (a r)).mp haq1
        exact tame_units_ker_le hqp hndvd he1 (ψ.comp (cyclModIncl f r)) hmem_ker
      · have hrp : r.1.Prime := Nat.prime_of_mem_primeFactors r.2
        have hrd_dvd : r.1 ∣ d := by
          have hr_f : r.1 ∣ f := Nat.dvd_of_mem_primeFactors r.2
          have hcop : Nat.Coprime r.1 (q.1 ^ (e - 1)) :=
            (hrp.coprime_iff_not_dvd.mpr fun h => hrq (Subtype.ext
              ((Nat.prime_dvd_prime_iff_eq hrp hqp).mp h))).pow_right _
          have hmul : q.1 ^ (e - 1) * d = f := Nat.mul_div_cancel' hqe1_dvd
          exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hr_f)
        have hr_d : r.1 ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hrp, hrd_dvd, hd_pos.ne'⟩
        have hfac_eq : d.factorization r.1 = f.factorization r.1 := by
          have hmul : q.1 ^ (e - 1) * d = f := Nat.mul_div_cancel' hqe1_dvd
          have hq_ne_r : q.1 ≠ r.1 := fun h => hrq (Subtype.ext h.symm)
          have h := congrArg (fun n => n.factorization r.1) hmul
          rw [Nat.factorization_mul (pow_ne_zero _ hqp.ne_zero) hd_pos.ne',
              Finsupp.add_apply, hqp.factorization_pow, Finsupp.single_eq_of_ne hq_ne_r.symm,
              zero_add] at h
          exact h
        have har1 : cyclModProj hd_pos hf hdf a ⟨r.1, hr_d⟩ = 1 := congrFun ha ⟨r.1, hr_d⟩
        have ha_r_eq1 : a r = 1 :=
          (unitsMap_eq_one_iff_of_eq (congrArg (r.1 ^ ·) hfac_eq) _ (a r)).mp har1
        rw [ha_r_eq1, map_one, map_one]
    have hle_d : fixedField φ ≤ cyclotomicSubfield d :=
      fixedField_le_cyclotomic_of_factors hd_pos hf hdf φ hle hker
    exact absurd (hmin d hd_pos hle_d) (not_le.mpr hd_lt)
  · -- (3) Wild exponent bound: `f.factorization q ≤ v_q(|G|) + 2` via `wild_units_ker_le`.
    intro q
    have hqp : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    set e := f.factorization q.1
    set v := (Fintype.card G).factorization q.1
    by_contra hgt
    have he_gt : v + 2 < e := by omega
    have hqe_dvd : q.1 ^ (e - (v + 2)) ∣ f :=
      (Nat.pow_dvd_pow q.1 (by omega : e - (v + 2) ≤ e)).trans (Nat.ordProj_dvd f q.1)
    set d := f / q.1 ^ (e - (v + 2))
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hf hqe_dvd) (pow_pos hqp.pos _)
    have hdf : d ∣ f := Nat.div_dvd_of_dvd hqe_dvd
    have hd_lt : d < f := Nat.div_lt_self hf (one_lt_pow₀ hqp.one_lt (by omega))
    have hfac_d_q : d.factorization q.1 = v + 2 := by
      have hmul : q.1 ^ (e - (v + 2)) * d = f := Nat.mul_div_cancel' hqe_dvd
      have h := congrArg (fun n => n.factorization q.1) hmul
      rw [Nat.factorization_mul (pow_ne_zero _ hqp.ne_zero) hd_pos.ne', Finsupp.add_apply,
          hqp.factorization_pow, Finsupp.single_eq_same] at h
      omega
    have hker : (cyclModProj hd_pos hf hdf).ker ≤ ψ.ker := by
      intro a ha
      rw [MonoidHom.mem_ker] at ha ⊢
      rw [cyclMod_hom_eq_prod G ψ a]
      refine Finset.prod_eq_one fun r _ => ?_
      by_cases hrq : r = q
      · subst hrq
        have hq_d : r.1 ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hqp, (hqp.dvd_iff_one_le_factorization hd_pos.ne').mpr (by omega),
            hd_pos.ne'⟩
        have haq1 : cyclModProj hd_pos hf hdf a ⟨r.1, hq_d⟩ = 1 := congrFun ha ⟨r.1, hq_d⟩
        have hmem_ker : a r ∈ (ZMod.unitsMap (Nat.pow_dvd_pow r.1 (by omega : v + 2 ≤ e))).ker := by
          rw [MonoidHom.mem_ker]
          exact (unitsMap_dvd_eq_one_iff (congrArg (r.1 ^ ·) hfac_d_q)
            (Nat.pow_dvd_pow r.1 (by omega : v + 2 ≤ e)) _ (a r)).mp haq1
        exact wild_units_ker_le hqp (by omega : v + 2 ≤ e) (ψ.comp (cyclModIncl f r)) hmem_ker
      · have hrp : r.1.Prime := Nat.prime_of_mem_primeFactors r.2
        have hrd_dvd : r.1 ∣ d := by
          have hr_f : r.1 ∣ f := Nat.dvd_of_mem_primeFactors r.2
          have hcop : Nat.Coprime r.1 (q.1 ^ (e - (v + 2))) :=
            (hrp.coprime_iff_not_dvd.mpr fun h => hrq (Subtype.ext
              ((Nat.prime_dvd_prime_iff_eq hrp hqp).mp h))).pow_right _
          have hmul : q.1 ^ (e - (v + 2)) * d = f := Nat.mul_div_cancel' hqe_dvd
          exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hr_f)
        have hr_d : r.1 ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hrp, hrd_dvd, hd_pos.ne'⟩
        have hfac_eq : d.factorization r.1 = f.factorization r.1 := by
          have hmul : q.1 ^ (e - (v + 2)) * d = f := Nat.mul_div_cancel' hqe_dvd
          have hq_ne_r : q.1 ≠ r.1 := fun h => hrq (Subtype.ext h.symm)
          have h := congrArg (fun n => n.factorization r.1) hmul
          rw [Nat.factorization_mul (pow_ne_zero _ hqp.ne_zero) hd_pos.ne',
              Finsupp.add_apply, hqp.factorization_pow, Finsupp.single_eq_of_ne hq_ne_r.symm,
              zero_add] at h
          exact h
        have har1 : cyclModProj hd_pos hf hdf a ⟨r.1, hr_d⟩ = 1 := congrFun ha ⟨r.1, hr_d⟩
        have ha_r_eq1 : a r = 1 :=
          (unitsMap_eq_one_iff_of_eq (congrArg (r.1 ^ ·) hfac_eq) _ (a r)).mp har1
        rw [ha_r_eq1, map_one, map_one]
    have hle_d : fixedField φ ≤ cyclotomicSubfield d :=
      fixedField_le_cyclotomic_of_factors hd_pos hf hdf φ hle hker
    exact absurd (hmin d hd_pos hle_d) (not_le.mpr hd_lt)

/-! ## 5. Map 2: `MarkedSpace G X` ↪ `ExtraChoices G S × TameSample G S X` -/

/-- Prime-to-`S` (tame) part of a positive integer `f`: `∏_{q ∈ f.primeFactors, q ∉ S} q^{v_q(f)}`. -/
def tamePart (S : PrimeSet) (f : ℕ) : ℕ :=
  ∏ q ∈ f.primeFactors.filter (fun r => ¬ ∃ qp ∈ S, qp.val = r), q ^ f.factorization q

/-- `S`-part (wild + extra primes) of `f`: `∏_{q ∈ f.primeFactors, q ∈ S} q^{v_q(f)}`. -/
def wildPart (S : PrimeSet) (f : ℕ) : ℕ :=
  ∏ q ∈ f.primeFactors.filter (fun r => ∃ qp ∈ S, qp.val = r), q ^ f.factorization q

lemma wildPart_mul_tamePart (S : PrimeSet) {f : ℕ} (hf : 0 < f) :
    wildPart S f * tamePart S f = f := by
  unfold wildPart tamePart
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact Nat.prod_factorization_pow_eq_self hf.ne'

lemma wildPart_pos (S : PrimeSet) (f : ℕ) : 0 < wildPart S f :=
  Finset.prod_pos fun _ hq => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _

lemma tamePart_pos (S : PrimeSet) (f : ℕ) : 0 < tamePart S f :=
  Finset.prod_pos fun _ hq => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _

lemma mem_primeFactors_tamePart_iff (S : PrimeSet) {f : ℕ} (hf : 0 < f) (r : ℕ) :
    r ∈ (tamePart S f).primeFactors ↔
      r ∈ f.primeFactors ∧ ¬ ∃ qp ∈ S, qp.val = r := by
  have hmul := wildPart_mul_tamePart S hf
  constructor
  · intro hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ tamePart S f := Nat.dvd_of_mem_primeFactors hr
    -- `r` divides a factor `q ^ v_q(f)` in `tamePart S f`, so `r = q`.
    obtain ⟨q, hq, hr_q⟩ := hrp.prime.exists_mem_finset_dvd hr_dvd
    have hq_mem := Finset.mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hrp hqp).mp (hrp.dvd_of_dvd_pow hr_q)
    rw [hrq]
    exact hq_mem
  · rintro ⟨hrf, hrnot⟩
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrf
    have he_pos : 0 < f.factorization r :=
      hrp.factorization_pos_of_dvd hf.ne' (Nat.dvd_of_mem_primeFactors hrf)
    have hr_dvd : r ∣ tamePart S f := by
      have hmem : r ∈ f.primeFactors.filter (fun r => ¬ ∃ qp ∈ S, qp.val = r) :=
        Finset.mem_filter.mpr ⟨hrf, hrnot⟩
      exact (dvd_pow_self r he_pos.ne').trans (Finset.dvd_prod_of_mem _ hmem)
    exact Nat.mem_primeFactors.mpr ⟨hrp, hr_dvd, (tamePart_pos S f).ne'⟩

lemma mem_primeFactors_wildPart_iff (S : PrimeSet) {f : ℕ} (hf : 0 < f) (r : ℕ) :
    r ∈ (wildPart S f).primeFactors ↔
      r ∈ f.primeFactors ∧ ∃ qp ∈ S, qp.val = r := by
  constructor
  · intro hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    obtain ⟨q, hq, hr_q⟩ := hrp.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hr)
    have hq_mem := Finset.mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hrp hqp).mp (hrp.dvd_of_dvd_pow hr_q)
    rw [hrq]
    exact hq_mem
  · rintro ⟨hrf, hrS⟩
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrf
    have he_pos : 0 < f.factorization r :=
      hrp.factorization_pos_of_dvd hf.ne' (Nat.dvd_of_mem_primeFactors hrf)
    have hr_dvd : r ∣ wildPart S f :=
      (dvd_pow_self r he_pos.ne').trans (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hrf, hrS⟩))
    exact Nat.mem_primeFactors.mpr ⟨hrp, hr_dvd, (wildPart_pos S f).ne'⟩

lemma wildPart_coprime_tamePart (S : PrimeSet) {f : ℕ} (hf : 0 < f) :
    Nat.Coprime (wildPart S f) (tamePart S f) := by
  refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
  have h1' := (mem_primeFactors_wildPart_iff S hf p).mp
    (Nat.mem_primeFactors.mpr ⟨hp, h1, (wildPart_pos S f).ne'⟩)
  have h2' := (mem_primeFactors_tamePart_iff S hf p).mp
    (Nat.mem_primeFactors.mpr ⟨hp, h2, (tamePart_pos S f).ne'⟩)
  exact h2'.2 h1'.2

lemma factorization_tamePart_eq (S : PrimeSet) {f : ℕ} (hf : 0 < f)
    {q : ℕ} (hq : q ∈ (tamePart S f).primeFactors) :
    (tamePart S f).factorization q = f.factorization q := by
  have hmul := wildPart_mul_tamePart S hf
  have hq_not_w : ¬ q ∣ wildPart S f := by
    intro hd
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have h1 := (mem_primeFactors_wildPart_iff S hf q).mp
      (Nat.mem_primeFactors.mpr ⟨hqp, hd, (wildPart_pos S f).ne'⟩)
    have h2 := (mem_primeFactors_tamePart_iff S hf q).mp hq
    exact h2.2 h1.2
  have h := congrArg (fun n => n.factorization q) hmul
  rw [Nat.factorization_mul (wildPart_pos S f).ne' (tamePart_pos S f).ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hq_not_w, zero_add] at h
  exact h

lemma factorization_wildPart_eq (S : PrimeSet) {f : ℕ} (hf : 0 < f)
    {q : ℕ} (hq : q ∈ (wildPart S f).primeFactors) :
    (wildPart S f).factorization q = f.factorization q := by
  have hmul := wildPart_mul_tamePart S hf
  have hq_not_t : ¬ q ∣ tamePart S f := by
    intro hd
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have h1 := (mem_primeFactors_tamePart_iff S hf q).mp
      (Nat.mem_primeFactors.mpr ⟨hqp, hd, (tamePart_pos S f).ne'⟩)
    have h2 := (mem_primeFactors_wildPart_iff S hf q).mp hq
    exact h1.2 h2.2
  have h := congrArg (fun n => n.factorization q) hmul
  rw [Nat.factorization_mul (wildPart_pos S f).ne' (tamePart_pos S f).ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hq_not_t, add_zero] at h
  exact h

/-- For `S ⊇ wildPrimes G`, `tamePart S (kwConductor (fixedField φ))` is squarefree and
`wildPart S (kwConductor (fixedField φ)) ∣ wildMod G S`! -/
lemma kwConductor_split_props
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    {S : PrimeSet} (hS : wildPrimes G ⊆ S) (φ : MarkedExt G) :
    let f := kwConductor (fixedField φ)
    Squarefree (tamePart S f) ∧ wildPart S f ∣ wildMod G S := by
  intro f
  have hf : 0 < f := (Nat.sInf_mem (hKW φ)).1
  obtain ⟨_, htame, hwild⟩ := kwConductor_prime_properties G hKW φ
  constructor
  · -- `Squarefree (tamePart S f)`: every prime factor has exponent `1`.
    rw [Nat.squarefree_iff_factorization_le_one (tamePart_pos S f).ne']
    intro r
    by_cases hr : r ∈ (tamePart S f).primeFactors
    · rw [factorization_tamePart_eq S hf hr]
      have hr' := (mem_primeFactors_tamePart_iff S hf r).mp hr
      have hnotS : tamePrime ⟨r, hr'.1⟩ ∉ S := fun h => hr'.2 ⟨tamePrime ⟨r, hr'.1⟩, h, rfl⟩
      have hnotW : tamePrime ⟨r, hr'.1⟩ ∉ wildPrimes G := fun h => hnotS (hS h)
      exact (htame ⟨r, hr'.1⟩ hnotW).le
    · have hzero : (tamePart S f).factorization r = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      omega
  · -- `wildPart S f ∣ wildMod G S`: compare prime factorizations.
    rw [← Nat.factorization_le_iff_dvd (wildPart_pos S f).ne' (wildMod_pos G S).ne']
    intro r
    by_cases hr : r ∈ (wildPart S f).primeFactors
    · rw [factorization_wildPart_eq S hf hr]
      have hr' := (mem_primeFactors_wildPart_iff S hf r).mp hr
      obtain ⟨qp, hqpS, hqpr⟩ := hr'.2
      have hle_exp : f.factorization r ≤ (Fintype.card G).factorization r + 2 := hwild ⟨r, hr'.1⟩
      -- `r ^ (v_r(|G|) + 2) ∣ wildMod G S` since `qp ∈ S` and `qp.val = r`.
      have hdvd_mod : r ^ ((Fintype.card G).factorization r + 2) ∣ wildMod G S := by
        rw [← hqpr]
        exact Finset.dvd_prod_of_mem (fun q : Nat.Primes => q.val ^ ((Fintype.card G).factorization q.val + 2)) hqpS
      have hle_mod : (Fintype.card G).factorization r + 2 ≤ (wildMod G S).factorization r := by
        have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr'.1
        exact (hrp.pow_dvd_iff_le_factorization (wildMod_pos G S).ne').mp hdvd_mod
      exact hle_exp.trans hle_mod
    · have hzero : (wildPart S f).factorization r = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      omega

/-- **Map 2:** Under Kronecker–Weber `hKW`, for ANY `S ⊇ wildPrimes G` (including any extra prime `p`),
maps `MarkedSpace G X` into `ExtraChoices G S × TameSample G S X`! -/
def markedToExtraSample
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    {S : PrimeSet} (hS : wildPrimes G ⊆ S) {X : ℝ} (φ : MarkedSpace G X) :
    ExtraChoices G S × TameSample G S X := by
  let f := kwConductor (fixedField φ.1)
  have hf : 0 < f := (Nat.sInf_mem (hKW φ.1)).1
  have hle : fixedField φ.1 ≤ cyclotomicSubfield f := (Nat.sInf_mem (hKW φ.1)).2
  let ψ : CyclMod f →* G := markedToCyclMod hf φ.1 hle
  have hprops := kwConductor_prime_properties G hKW φ.1
  have hsplit := kwConductor_split_props G hKW hS φ.1
  -- (A) Extra choice at `S`: pull back `ψ`'s `S`-coordinates to `CyclMod (wildMod G S)`.
  let fS := wildPart S f
  have hfS_pos : 0 < fS := wildPart_pos S f
  have hfS_dvd_f : fS ∣ f := ⟨tamePart S f, (wildPart_mul_tamePart S hf).symm⟩
  have hfS_dvd_M : fS ∣ wildMod G S := hsplit.2
  -- Embedding `CyclMod fS →* CyclMod f` putting `1` on prime factors outside `S`.
  let inclS : CyclMod fS →* CyclMod f :=
    { toFun := fun a q =>
        if hq : q.1 ∈ fS.primeFactors then
          have hfac : fS.factorization q.1 = f.factorization q.1 :=
            factorization_wildPart_eq S hf hq
          unitsEqEquiv (by rw [hfac]) (a ⟨q.1, hq⟩)
        else 1
      map_one' := by
        funext q
        split_ifs with hq
        · exact map_one _
        · rfl
      map_mul' := fun a b => by
        funext q
        rw [Pi.mul_apply]
        split_ifs with hq
        · exact map_mul _ _ _
        · simp }
  let extra : ExtraChoices G S := (ψ.comp inclS).comp (cyclModProj hfS_pos (wildMod_pos G S) hfS_dvd_M)
  -- (B) Tame sample outside `S`: modulus `n = tamePart S f` and coordinate labels!
  let n := tamePart S f
  have hn_pos : 0 < n := tamePart_pos S f
  have hn_le_f : n ≤ f := Nat.le_of_dvd hf ⟨fS, by rw [mul_comm]; exact (wildPart_mul_tamePart S hf).symm⟩
  have hn_mem : n ∈ tameConductors X := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, ?_⟩, hsplit.1⟩
    exact Nat.le_floor ((Nat.cast_le.mpr hn_le_f).trans φ.2)
  let label : ∀ q : ↥n.primeFactors, ↥(tameLabels G S (tamePrime q)) := fun q => by
    have hq_info := (mem_primeFactors_tamePart_iff S hf q.1).mp q.2
    let qf : f.primeFactors := ⟨q.1, hq_info.1⟩
    have hnotS : tamePrime q ∉ S := fun h => hq_info.2 ⟨tamePrime q, h, rfl⟩
    have hnotW : tamePrime q ∉ wildPrimes G := fun h => hnotS (hS h)
    have hfac1 : f.factorization q.1 = 1 := hprops.2.1 qf hnotW
    let ψq : (ZMod (tamePrime q).val)ˣ →* G :=
      (ψ.comp (cyclModIncl f qf)).comp (unitsPowOneEquiv hfac1).symm.toMonoidHom
    let g := (primeHomEquiv G (tamePrime q) ψq).1
    have hord : orderOf g ∣ (tamePrime q).val - 1 := (primeHomEquiv G (tamePrime q) ψq).2
    have hg_ne1 : g ≠ 1 := by
      intro hg1
      apply hprops.1 qf
      ext x
      have hψq1 : ψq = 1 := by
        apply (primeHomEquiv G (tamePrime q)).injective
        apply Subtype.ext
        simpa [g] using hg1
      have h1 := congrArg (fun h : (ZMod (tamePrime q).val)ˣ →* G => h (unitsPowOneEquiv hfac1 x)) hψq1
      change ψ (cyclModIncl f qf ((unitsPowOneEquiv hfac1).symm (unitsPowOneEquiv hfac1 x))) = 1 at h1
      rwa [MulEquiv.symm_apply_apply] at h1
    refine ⟨g, ?_⟩
    simp only [tameLabels, hnotS, ↓reduceIte, tameInertiaElems, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨hg_ne1, hord⟩
  exact (extra, ⟨⟨n, hn_mem⟩, label⟩)

/-- **Exact inertia preservation for Map 2 (ramified tame primes):**
For every `q` dividing the tame modulus `n`, `Marked.inertiaImage (galEquiv φ.1) (tamePrime q)`
equals `Subgroup.zpowers (label q)`. -/
theorem markedToExtraSample_inertiaImage_of_mem
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    {S : PrimeSet} (hS : wildPrimes G ⊆ S) {X : ℝ} (φ : MarkedSpace G X)
    (q : ↥(markedToExtraSample G hKW hS φ).2.1.1.primeFactors) :
    Marked.inertiaImage (galEquiv φ.1) (tamePrime q) =
      Subgroup.zpowers ((markedToExtraSample G hKW hS φ).2.2 q).1 := by
  let f := kwConductor (fixedField φ.1)
  have hf : 0 < f := (Nat.sInf_mem (hKW φ.1)).1
  have hle : fixedField φ.1 ≤ cyclotomicSubfield f := (Nat.sInf_mem (hKW φ.1)).2
  let ψ := markedToCyclMod hf φ.1 hle
  have hprops := kwConductor_prime_properties G hKW φ.1
  have hq_info := (mem_primeFactors_tamePart_iff S hf q.1).mp q.2
  let qf : f.primeFactors := ⟨q.1, hq_info.1⟩
  have hnotS : tamePrime q ∉ S := fun h => hq_info.2 ⟨tamePrime q, h, rfl⟩
  have hnotW : tamePrime q ∉ wildPrimes G := fun h => hnotS (hS h)
  have hfac1 : f.factorization q.1 = 1 := hprops.2.1 qf hnotW
  let ψq : (ZMod (tamePrime q).val)ˣ →* G :=
    (ψ.comp (cyclModIncl f qf)).comp (unitsPowOneEquiv hfac1).symm.toMonoidHom
  have hin : Marked.inertiaImage (galEquiv φ.1) (tamePrime q) = (ψ.comp (cyclModIncl f qf)).range :=
    inertiaImage_eq_coord_range hf φ.1 hle qf
  have hrange_eq : (ψ.comp (cyclModIncl f qf)).range = ψq.range := by
    ext y
    simp only [MonoidHom.mem_range, MonoidHom.comp_apply, ψq]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨unitsPowOneEquiv hfac1 x, ?_⟩
      change ψ (cyclModIncl f qf ((unitsPowOneEquiv hfac1).symm (unitsPowOneEquiv hfac1 x))) = _
      rw [MulEquiv.symm_apply_apply]
    · rintro ⟨u, rfl⟩
      exact ⟨(unitsPowOneEquiv hfac1).symm u, rfl⟩
  rw [hin, hrange_eq, primeHom_range_eq_zpowers (tamePrime q) ψq]
  rfl

/-- **Exact inertia preservation for Map 2 (unramified tame primes):**
For every prime `q ∉ S` not dividing the tame modulus `n`, `Marked.inertiaImage (galEquiv φ.1) q = ⊥`. -/
theorem markedToExtraSample_inertiaImage_of_not_mem
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    {S : PrimeSet} (hS : wildPrimes G ⊆ S) {X : ℝ} (φ : MarkedSpace G X)
    {q : Nat.Primes} (hqS : q ∉ S)
    (hqn : q.val ∉ (markedToExtraSample G hKW hS φ).2.1.1.primeFactors) :
    Marked.inertiaImage (galEquiv φ.1) q = ⊥ := by
  let f := kwConductor (fixedField φ.1)
  have hf : 0 < f := (Nat.sInf_mem (hKW φ.1)).1
  have hle : fixedField φ.1 ≤ cyclotomicSubfield f := (Nat.sInf_mem (hKW φ.1)).2
  have hqf : q.val ∉ f.primeFactors := by
    intro hmem
    apply hqn
    change q.val ∈ (tamePart S f).primeFactors
    rw [mem_primeFactors_tamePart_iff S hf]
    refine ⟨hmem, ?_⟩
    rintro ⟨qp, hqpS, hval⟩
    exact hqS (Subtype.ext hval.symm ▸ hqpS)
  exact inertiaImage_eq_bot_of_not_mem hf φ.1 hle hqf

/-- **Avoidance preservation for Map 2:** if `g ∉ Marked.inertiaImage (galEquiv φ.1) q` for all
`q ∈ T`, then every label of `markedToExtraSample φ` at a prime in `T` lies in
`tameInertiaElemsAvoid G g`. -/
theorem markedToExtraSample_avoid
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    {S : PrimeSet} (hS : wildPrimes G ⊆ S) {X : ℝ} (φ : MarkedSpace G X)
    {T : PrimeSet} {g : G}
    (havoid : ∀ q ∈ T, g ∉ Marked.inertiaImage (galEquiv φ.1) q)
    (q : ↥(markedToExtraSample G hKW hS φ).2.1.1.primeFactors)
    (hqT : tamePrime q ∈ T) :
    ((markedToExtraSample G hKW hS φ).2.2 q).1 ∈ tameInertiaElemsAvoid G g (tamePrime q) := by
  have hmem : ((markedToExtraSample G hKW hS φ).2.2 q).1 ∈ tameInertiaElems G (tamePrime q) := by
    have h := ((markedToExtraSample G hKW hS φ).2.2 q).2
    unfold tameLabels at h
    split_ifs at h with hqS
    · exact absurd h (Finset.notMem_empty _)
    · exact h
  refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
  intro hz
  apply havoid (tamePrime q) hqT
  rw [markedToExtraSample_inertiaImage_of_mem G hKW hS φ q, hz]
  exact Subgroup.mem_zpowers g

/-- **Key Reconstruction Identity:** `φ.1.1 g` is completely determined by `markedToExtraSample φ`! -/
lemma marked_apply_eq_extra_mul_tame
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    {S : PrimeSet} (hS : wildPrimes G ⊆ S) {X : ℝ} (φ : MarkedSpace G X) (g : GQ) :
    let res := markedToExtraSample G hKW hS φ
    φ.1.1 g = res.1 (cyclModMap (wildMod G S) g) *
      tameSampleHom G res.2 (cyclModMap res.2.1.1 g) := by
  intro res
  let f := kwConductor (fixedField φ.1)
  have hf : 0 < f := (Nat.sInf_mem (hKW φ.1)).1
  have hle : fixedField φ.1 ≤ cyclotomicSubfield f := (Nat.sInf_mem (hKW φ.1)).2
  let ψ := markedToCyclMod hf φ.1 hle
  have hprops := kwConductor_prime_properties G hKW φ.1
  have hsplit := kwConductor_split_props G hKW hS φ.1
  rw [← markedToCyclMod_comp hf φ.1 hle g, cyclMod_hom_eq_prod G ψ (cyclModMap f g)]
  -- Partition `f.primeFactors` into `S`-primes (`wildPart S f`) and non-`S` primes (`tamePart S f`).
  have hpart :
      (∏ q : f.primeFactors, ψ (cyclModIncl f q (cyclModMap f g q))) =
        (∏ q ∈ (Finset.univ : Finset f.primeFactors).filter
            (fun q => q.1 ∈ (wildPart S f).primeFactors),
          ψ (cyclModIncl f q (cyclModMap f g q))) *
        (∏ q ∈ (Finset.univ : Finset f.primeFactors).filter
            (fun q => q.1 ∉ (wildPart S f).primeFactors),
          ψ (cyclModIncl f q (cyclModMap f g q))) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [hpart]
  congr 1
  · -- First factor = `res.1 (cyclModMap (wildMod G S) g)`.
    let fS := wildPart S f
    have hfS_pos : 0 < fS := wildPart_pos S f
    have hfS_dvd_M : fS ∣ wildMod G S := hsplit.2
    -- Unfold `res.1 (cyclModMap (wildMod G S) g)` using `cyclModProj_comp_cyclModMap`.
    have hextra :
        res.1 (cyclModMap (wildMod G S) g) =
          ψ (fun q : f.primeFactors =>
            if hq : q.1 ∈ fS.primeFactors then
              unitsEqEquiv (by rw [factorization_wildPart_eq S hf hq])
                (cyclModMap fS g ⟨q.1, hq⟩)
            else 1) := by
      change ψ _ = _
      congr 1
      funext q
      dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
      split_ifs with hq
      · congr 1
        exact congrFun (cyclModProj_comp_cyclModMap hfS_pos (wildMod_pos G S) hfS_dvd_M g) ⟨q.1, hq⟩
      · rfl
    rw [hextra, cyclMod_hom_eq_prod G ψ]
    rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset f.primeFactors))
      (p := fun q => q.1 ∈ fS.primeFactors)]
    have hrest1 :
        ∏ q ∈ (Finset.univ : Finset f.primeFactors).filter (fun q => q.1 ∉ fS.primeFactors),
          ψ (cyclModIncl f q (if hq : q.1 ∈ fS.primeFactors then
            unitsEqEquiv (by rw [factorization_wildPart_eq S hf hq]) (cyclModMap fS g ⟨q.1, hq⟩)
            else 1)) = 1 := by
      refine Finset.prod_eq_one fun q hq => ?_
      have hnot : q.1 ∉ fS.primeFactors := (Finset.mem_filter.mp hq).2
      simp [hnot]
    rw [hrest1, mul_one]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hmem : q.1 ∈ fS.primeFactors := (Finset.mem_filter.mp hq).2
    simp only [hmem, ↓reduceDIte]
    congr 2
    exact (unitsEqEquiv_cyclPowMap (qp := ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩)
      (factorization_wildPart_eq S hf hmem) g).symm
  · -- Second factor = `tameSampleHom G res.2 (cyclModMap res.2.1.1 g)`.
    let n := tamePart S f
    change _ = ∏ q : n.primeFactors, _
    symm
    refine Finset.prod_nbij
      (fun q : n.primeFactors => (⟨q.1, ((mem_primeFactors_tamePart_iff S hf q.1).mp q.2).1⟩ : f.primeFactors))
      ?_ ?_ ?_ ?_
    · intro q _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hmem
      have h1 := (mem_primeFactors_wildPart_iff S hf q.1).mp hmem
      have h2 := (mem_primeFactors_tamePart_iff S hf q.1).mp q.2
      exact h2.2 h1.2
    · intro q₁ _ q₂ _ heq
      exact Subtype.ext (congrArg (Subtype.val : f.primeFactors → ℕ) heq)
    · intro r hr
      have hnot_w : r.1 ∉ (wildPart S f).primeFactors :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
      have hr_n : r.1 ∈ n.primeFactors := by
        rw [mem_primeFactors_tamePart_iff S hf]
        refine ⟨r.2, fun hS' => hnot_w ?_⟩
        rw [mem_primeFactors_wildPart_iff S hf]
        exact ⟨r.2, hS'⟩
      exact ⟨⟨r.1, hr_n⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Subtype.ext rfl⟩
    · intro q _
      have hq_info := (mem_primeFactors_tamePart_iff S hf q.1).mp q.2
      let qf : f.primeFactors := ⟨q.1, hq_info.1⟩
      have hnotS : tamePrime q ∉ S := fun h => hq_info.2 ⟨tamePrime q, h, rfl⟩
      have hnotW : tamePrime q ∉ wildPrimes G := fun h => hnotS (hS h)
      have hfac_f : f.factorization q.1 = 1 := hprops.2.1 qf hnotW
      have hfac_n : n.factorization q.1 = 1 :=
        (factorization_tamePart_eq S hf q.2).trans hfac_f
      -- `((primeHomEquiv G qp).symm (primeHomEquiv G qp ψq)) (unitsPowOneEquiv hfac_n (cyclModMap n g q))`
      -- equals `ψ (cyclModIncl f qf (cyclModMap f g qf))`!
      let ψq : (ZMod (tamePrime q).val)ˣ →* G :=
        (ψ.comp (cyclModIncl f qf)).comp (unitsPowOneEquiv hfac_f).symm.toMonoidHom
      have hsymm : (primeHomEquiv G (tamePrime q)).symm (primeHomEquiv G (tamePrime q) ψq) = ψq :=
        (primeHomEquiv G (tamePrime q)).symm_apply_apply ψq
      have hord : orderOf (res.2.2 q).1 ∣ (tamePrime q).val - 1 :=
        (primeHomEquiv G (tamePrime q) ψq).2
      have hstep :
          (primeHomEquiv G (tamePrime q)).symm ⟨(res.2.2 q).1, hord⟩
            (unitsPowOneEquiv hfac_n (cyclModMap n g q)) =
          ψq (unitsPowOneEquiv hfac_n (cyclModMap n g q)) := by
        exact congrArg (fun h : (ZMod (tamePrime q).val)ˣ →* G =>
          h (unitsPowOneEquiv hfac_n (cyclModMap n g q))) hsymm
      refine hstep.trans ?_
      dsimp only [ψq, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      exact congrArg (fun x => ψ (cyclModIncl f qf x))
        (unitsPowOneEquiv_symm_cyclPowMap (qp := ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩)
          hfac_n hfac_f g)

/-- **Injectivity of Map 2:** `markedToExtraSample : MarkedSpace G X → ExtraChoices G S × TameSample G S X`
is injective! -/
theorem markedToExtraSample_injective
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    {S : PrimeSet} (hS : wildPrimes G ⊆ S) {X : ℝ} :
    Function.Injective (markedToExtraSample G hKW hS (X := X)) := by
  intro φ₁ φ₂ heq
  apply Subtype.ext
  apply Subtype.ext
  ext g
  rw [marked_apply_eq_extra_mul_tame G hKW hS φ₁ g,
      marked_apply_eq_extra_mul_tame G hKW hS φ₂ g, heq]

end MarkedMaps

end ECPoints.Conductor

#print axioms ECPoints.Conductor.tameSampleToMarked_mem_markedSpace
#print axioms ECPoints.Conductor.tameSampleToMarked_inertiaImage_of_mem
#print axioms ECPoints.Conductor.tameSampleToMarked_inertiaImage_of_not_mem
#print axioms ECPoints.Conductor.kwConductor_tameSample_eq
#print axioms ECPoints.Conductor.tameSampleToMarked_injective
#print axioms ECPoints.Conductor.markedToExtraSample_inertiaImage_of_mem
#print axioms ECPoints.Conductor.markedToExtraSample_inertiaImage_of_not_mem
#print axioms ECPoints.Conductor.markedToExtraSample_avoid
#print axioms ECPoints.Conductor.markedToExtraSample_injective
