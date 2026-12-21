import Bridge.Sieve
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Conductor-ordered multiplicative weights for finite abelian groups

Implements the exact squarefree multiplicative weight function `w_G(m)` of
`abelian.tex` §1.2 (`#L135-L152`):
- `cyclicSubgroups G`: nontrivial cyclic subgroups `𝒞` of `G`, with `τ(G) = |𝒞|`.
- `tau_pos`: `0 < τ(G)` for nontrivial finite `G`.
- `tau_strict_lt_of_lt`: `τ(H) < τ(G)` for every proper subgroup `H < G`
  (the strict logarithmic-exponent drop making nonsurjections negligible).
- `localWeight G S q`: `w_G(q) = ∑_{C ∈ 𝒞, |C| ∣ q-1} φ(|C|)` for `q ∉ S`.
- `localWeight_eq_card_sub_one`: `w_G(q) = |G| - 1` whenever `q ∉ S` and
  `exp(G) ∣ q - 1`.
- Exact finite-sum split identities `A_sum_split` and `A_sum_insert` feeding
  directly into `ECPoints.Conductor.Sieve`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor

open scoped BigOperators Classical

/-! ## 1. Nontrivial cyclic subgroups `𝒞` and `τ(G)` -/

section CyclicSubgroups

variable (G : Type*) [Group G] [Fintype G]

/-- The finite set `𝒞` of nontrivial cyclic subgroups of `G`. -/
def cyclicSubgroups : Finset (Subgroup G) :=
  Finset.univ.filter fun C : Subgroup G => C ≠ ⊥ ∧ IsCyclic C

/-- The logarithmic-exponent parameter `τ(G) = |𝒞|`. -/
def tau : ℕ := (cyclicSubgroups G).card

theorem mem_cyclicSubgroups {C : Subgroup G} :
    C ∈ cyclicSubgroups G ↔ C ≠ ⊥ ∧ IsCyclic C := by
  simp [cyclicSubgroups]

theorem zpowers_mem_cyclicSubgroups {g : G} (hg : g ≠ 1) :
    Subgroup.zpowers g ∈ cyclicSubgroups G := by
  rw [mem_cyclicSubgroups]
  refine ⟨?_, inferInstance⟩
  intro hbot
  have hm : g ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_zpowers g
  exact hg (Subgroup.mem_bot.mp hm)

theorem tau_pos [Nontrivial G] : 0 < tau G := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact Finset.card_pos.mpr ⟨Subgroup.zpowers g, zpowers_mem_cyclicSubgroups G hg⟩

/-- Every proper subgroup `H < G` has strictly fewer nontrivial cyclic subgroups. -/
theorem tau_strict_lt_of_lt {H : Subgroup G} (hH : H < ⊤) :
    tau H < tau G := by
  unfold tau
  let f : Subgroup H → Subgroup G := Subgroup.map H.subtype
  have hf_inj : Function.Injective f := Subgroup.map_injective H.subtype_injective
  have hf_sub : (cyclicSubgroups H).image f ⊆ cyclicSubgroups G := by
    intro C hC
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
    rw [mem_cyclicSubgroups] at hD ⊢
    refine ⟨?_, ?_⟩
    · intro hbot
      apply hD.1
      apply Subgroup.map_injective H.subtype_injective
      simpa [f] using hbot
    · obtain ⟨⟨x, hx⟩, hgen⟩ := hD.2
      refine ⟨⟨x.1, ⟨x, hx, rfl⟩⟩, fun ⟨y, hy⟩ => ?_⟩
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨n, hn⟩ := hgen ⟨z, hz⟩
      refine ⟨n, Subtype.ext ?_⟩
      have h1 : (⟨x, hx⟩ : D) ^ n = ⟨z, hz⟩ := hn
      have h2 := congrArg (fun t : D => (t.1 : G)) h1
      simpa using h2
  have hex : ∃ g : G, g ∉ H := by
    by_contra hall
    push Not at hall
    exact hH.ne (eq_top_iff.mpr fun g _ => hall g)
  obtain ⟨g, hg⟩ := hex
  have hg1 : g ≠ 1 := fun h => hg (h ▸ H.one_mem)
  have hmemG : Subgroup.zpowers g ∈ cyclicSubgroups G :=
    zpowers_mem_cyclicSubgroups G hg1
  have hnotmem : Subgroup.zpowers g ∉ (cyclicSubgroups H).image f := by
    intro him
    obtain ⟨D, _, hDeq⟩ := Finset.mem_image.mp him
    have : g ∈ Subgroup.map H.subtype D := by
      change g ∈ f D
      rw [hDeq]
      exact Subgroup.mem_zpowers g
    obtain ⟨x, _, hxg⟩ := this
    exact hg (hxg ▸ x.2)
  have hss : (cyclicSubgroups H).image f ⊂ cyclicSubgroups G :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hf_sub, fun heq => hnotmem (heq ▸ hmemG)⟩
  calc
    (cyclicSubgroups H).card = ((cyclicSubgroups H).image f).card :=
      (Finset.card_image_of_injective _ hf_inj).symm
    _ < (cyclicSubgroups G).card := Finset.card_lt_card hss

/-- Partition identity: summing `φ(|C|)` over all nontrivial cyclic subgroups `C` of `G`
counts every nonidentity element of `G` exactly once, hence equals `|G| - 1`. -/
theorem sum_totient_cyclicSubgroups :
    ∑ C ∈ cyclicSubgroups G, Nat.totient (Nat.card C) = Fintype.card G - 1 := by
  have hcard : ∀ C ∈ cyclicSubgroups G,
      Nat.totient (Nat.card C) =
        ((Finset.univ.filter fun g : G => g ≠ 1).filter
          fun g => Subgroup.zpowers g = C).card := by
    intro C hC
    rw [mem_cyclicSubgroups] at hC
    obtain ⟨hCne, hCcyc⟩ := hC
    -- Number of generators of finite cyclic group `C` is `φ(|C|)`.
    have hgen_card :
        (Finset.univ.filter fun x : C => ∀ y : C, y ∈ Subgroup.zpowers x).card =
          Nat.totient (Fintype.card C) := by
      have htot := IsCyclic.card_orderOf_eq_totient (α := C) (d := Fintype.card C) dvd_rfl
      convert htot using 2
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have htop : Subgroup.zpowers x = ⊤ := eq_top_iff.mpr fun y _ => hx y
        have hc := congrArg (fun S : Subgroup C => Nat.card S) htop
        rw [Nat.card_zpowers, Subgroup.card_top, Nat.card_eq_fintype_card] at hc
        exact hc
      · intro ho y
        have htop : Subgroup.zpowers x = ⊤ := by
          apply Subgroup.eq_top_of_card_eq
          rw [Nat.card_zpowers, ho, Nat.card_eq_fintype_card]
        rw [htop]
        trivial
    rw [Nat.card_eq_fintype_card, ← hgen_card]
    refine Finset.card_bij (fun (x : C) _ => (x : G)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hz : Subgroup.zpowers (x : G) = C := by
        ext g
        constructor
        · rintro ⟨n, rfl⟩
          exact C.zpow_mem x.2 n
        · intro hg
          obtain ⟨n, hn⟩ := hx ⟨g, hg⟩
          exact ⟨n, congrArg Subtype.val hn⟩
      refine ⟨?_, hz⟩
      intro hx1
      apply hCne
      rw [← hz, hx1]
      simp
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      have hgC : g ∈ C := hg.2 ▸ Subgroup.mem_zpowers g
      refine ⟨⟨g, hgC⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro y
      have hy : (y : G) ∈ Subgroup.zpowers g := hg.2.symm ▸ y.2
      obtain ⟨n, hn⟩ := hy
      exact ⟨n, Subtype.ext hn⟩
  rw [Finset.sum_congr rfl hcard]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun g : G => g ≠ 1)
    (t := cyclicSubgroups G)
    (f := fun g : G => Subgroup.zpowers g)
    (fun g hg => zpowers_mem_cyclicSubgroups G (Finset.mem_filter.mp hg).2)
  rw [← hpart]
  have h1 : (Finset.univ.filter fun g : G => g ≠ 1) = Finset.univ.erase (1 : G) := by
    ext g; simp
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

end CyclicSubgroups

/-! ## 2. Local conductor weight `w_G(q)` and squarefree multiplicative weight `w_G(m)` -/

section Weights

variable (G : Type*) [Group G] [Fintype G]

/-- Local tame conductor weight `w_G(q) = ∑_{C ∈ 𝒞, |C| ∣ q-1} φ(|C|)` for `q ∉ S`. -/
def localWeight (S : PrimeSet) (q : Nat.Primes) : ℕ :=
  if q ∈ S then 0
  else ∑ C ∈ cyclicSubgroups G,
    if Nat.card C ∣ q.val - 1 then Nat.totient (Nat.card C) else 0

theorem localWeight_mem (S : PrimeSet) {q : Nat.Primes} (hq : q ∈ S) :
    localWeight G S q = 0 := by
  simp [localWeight, hq]

/-- For `q ∉ S` with `q ≡ 1 (mod exp G)`, every cyclic subgroup divides `q - 1`, so
`w_G(q) = |G| - 1`. -/
theorem localWeight_eq_card_sub_one (S : PrimeSet) {q : Nat.Primes} (hqS : q ∉ S)
    (hqmod : (q.val : ZMod (Monoid.exponent G)) = 1) :
    localWeight G S q = Fintype.card G - 1 := by
  simp only [localWeight, hqS, ↓reduceIte]
  have hdiv_exp : Monoid.exponent G ∣ q.val - 1 := by
    have hq1 : 1 ≤ q.val := q.property.one_lt.le
    have hsub : ((q.val - 1 : ℕ) : ZMod (Monoid.exponent G)) = 0 := by
      rw [Nat.cast_sub hq1, hqmod, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hsub
  have hall : ∀ C ∈ cyclicSubgroups G, Nat.card C ∣ q.val - 1 := by
    intro C hC
    obtain ⟨_, hcyc⟩ := (mem_cyclicSubgroups G).mp hC
    obtain ⟨g, hg⟩ := hcyc
    have hord : Nat.card C = orderOf (g : G) := by
      have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun y _ => hg y
      have hc := congrArg (fun S : Subgroup C => Nat.card S) htop
      rw [Nat.card_zpowers, Subgroup.card_top] at hc
      rw [← hc, Subgroup.orderOf_coe]
    rw [hord]
    exact (orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one (g : G))).trans hdiv_exp
  calc
    ∑ C ∈ cyclicSubgroups G,
        (if Nat.card C ∣ q.val - 1 then Nat.totient (Nat.card C) else 0)
      = ∑ C ∈ cyclicSubgroups G, Nat.totient (Nat.card C) := by
        refine Finset.sum_congr rfl fun C hC => ?_
        simp only [hall C hC, ↓reduceIte]
    _ = Fintype.card G - 1 := sum_totient_cyclicSubgroups G

/-- For `g ≠ 1`, `φ(orderOf g)` is a lower bound `1 ≤ φ(orderOf g) ≤ |G| - 1`. -/
theorem totient_orderOf_bounds {g : G} (hg : g ≠ 1) :
    1 ≤ Nat.totient (orderOf g) ∧ Nat.totient (orderOf g) ≤ Fintype.card G - 1 := by
  have hpos : 0 < orderOf g := orderOf_pos g
  refine ⟨Nat.totient_pos.mpr hpos, ?_⟩
  rw [← sum_totient_cyclicSubgroups G]
  have hmem : Subgroup.zpowers g ∈ cyclicSubgroups G :=
    zpowers_mem_cyclicSubgroups G hg
  have hord : Nat.card (Subgroup.zpowers g) = orderOf g := Nat.card_zpowers g
  rw [← hord]
  exact Finset.single_le_sum (f := fun C : Subgroup G => Nat.totient (Nat.card C))
    (fun _ _ => Nat.zero_le _) hmem

/-- General squarefree multiplicative weight from an arbitrary prime weight `f : Nat.Primes → ℝ`. -/
def sqfreeMult (f : Nat.Primes → ℝ) (m : ℕ) : ℝ :=
  if Squarefree m then
    ∏ q ∈ m.primeFactors.attach, f ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
  else 0

theorem sqfreeMult_zero (f : Nat.Primes → ℝ) : sqfreeMult f 0 = 0 := by
  simp [sqfreeMult]

theorem sqfreeMult_one (f : Nat.Primes → ℝ) : sqfreeMult f 1 = 1 := by
  unfold sqfreeMult
  simp only [squarefree_one, ↓reduceIte]
  exact Finset.prod_eq_one fun q _ => absurd q.2 (by simp)

theorem sqfreeMult_nonneg {f : Nat.Primes → ℝ} (hf : ∀ q, 0 ≤ f q) (m : ℕ) :
    0 ≤ sqfreeMult f m := by
  unfold sqfreeMult
  split_ifs
  · exact Finset.prod_nonneg fun q _ => hf _
  · exact le_rfl

theorem sqfreeMult_mul_prime {f : Nat.Primes → ℝ} {q : Nat.Primes} {k : ℕ}
    (hk : ¬ q.val ∣ k) :
    sqfreeMult f (q.val * k) = f q * sqfreeMult f k := by
  have hcop : Nat.Coprime q.val k := q.property.coprime_iff_not_dvd.mpr hk
  have hsq_iff : Squarefree (q.val * k) ↔ Squarefree k := by
    rw [Nat.squarefree_mul hcop]
    exact and_iff_right q.property.squarefree
  by_cases hsk : Squarefree k
  · have hsqk : Squarefree (q.val * k) := hsq_iff.mpr hsk
    have hk0 : k ≠ 0 := hsk.ne_zero
    have hq0 : q.val ≠ 0 := q.property.ne_zero
    simp only [sqfreeMult, hsqk, hsk, ↓reduceIte]
    have hpf : (q.val * k).primeFactors = insert q.val k.primeFactors := by
      rw [Nat.primeFactors_mul hq0 hk0, q.property.primeFactors, Finset.singleton_union]
    have hqnot : q.val ∉ k.primeFactors := fun h =>
      hk (Nat.dvd_of_mem_primeFactors h)
    have hprod_eq : ∀ (s : Finset ℕ) (hs : ∀ r ∈ s, r.Prime),
        (∏ r ∈ s.attach, f ⟨r.1, hs r.1 r.2⟩) =
          ∏ r ∈ s, if hr : r.Prime then f ⟨r, hr⟩ else 1 := by
      intro s hs
      rw [← Finset.prod_attach s (fun r => if hr : r.Prime then f ⟨r, hr⟩ else 1)]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp [hs r.1 r.2]
    rw [hprod_eq _ (fun _ hr => Nat.prime_of_mem_primeFactors hr),
        hprod_eq _ (fun _ hr => Nat.prime_of_mem_primeFactors hr),
        hpf, Finset.prod_insert hqnot]
    simp only [q.property, ↓reduceDIte]
    rfl
  · have hnsqk : ¬ Squarefree (q.val * k) := fun h => hsk (hsq_iff.mp h)
    simp [sqfreeMult, hsk, hnsqk]

theorem sqfreeMult_congr_of_not_dvd {f₁ f₂ : Nat.Primes → ℝ} {q : Nat.Primes} {k : ℕ}
    (hk : ¬ q.val ∣ k) (heq : ∀ r : Nat.Primes, r ≠ q → f₁ r = f₂ r) :
    sqfreeMult f₁ k = sqfreeMult f₂ k := by
  unfold sqfreeMult
  split_ifs with hsk
  · refine Finset.prod_congr rfl fun r _ => heq _ ?_
    intro hreq
    apply hk
    have hrval : r.1 = q.val := congrArg Subtype.val hreq
    exact hrval ▸ Nat.dvd_of_mem_primeFactors r.2
  · rfl

/-! ## 3. Exact finite-sum identities for `ECPoints.Conductor.Sieve` -/

/-- Prime weight with exclusion `a` on primes in `T`. -/
def sievePrimeWeight (S : PrimeSet) (a : ℝ) (T : PrimeSet) (q : Nat.Primes) : ℝ :=
  if q ∈ T then (localWeight G S q : ℝ) - a else (localWeight G S q : ℝ)

/-- Full conductor-weight sum `D(x) = ∑_{1 ≤ m ≤ x} w_G(m)`. -/
def D_sum (S : PrimeSet) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, sqfreeMult (fun q => (localWeight G S q : ℝ)) m

/-- Sieved conductor-weight sum `A(T, x)` subtracting `a` at each `q ∈ T`. -/
def A_sum (S : PrimeSet) (a : ℝ) (T : PrimeSet) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, sqfreeMult (sievePrimeWeight G S a T) m

/-- Cofactor sum `Z(T, q, x)` restricting to `q ∤ m`. -/
def Z_sum (S : PrimeSet) (a : ℝ) (T : PrimeSet) (q : Nat.Primes) (x : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => ¬ q.val ∣ m),
    sqfreeMult (sievePrimeWeight G S a T) m

theorem A_sum_empty (S : PrimeSet) (a : ℝ) (x : ℝ) :
    A_sum G S a ∅ x = D_sum G S x := by
  unfold A_sum D_sum
  have hf : sievePrimeWeight G S a ∅ = fun q => (localWeight G S q : ℝ) := by
    ext q
    simp [sievePrimeWeight]
  rw [hf]

theorem Z_sum_nonneg_le (S : PrimeSet) (a : ℝ) (T : PrimeSet) (q : Nat.Primes) (x : ℝ)
    (hnonneg : ∀ r : Nat.Primes, 0 ≤ sievePrimeWeight G S a T r) :
    0 ≤ Z_sum G S a T q x ∧ Z_sum G S a T q x ≤ A_sum G S a T x := by
  have hterm : ∀ m, 0 ≤ sqfreeMult (sievePrimeWeight G S a T) m :=
    sqfreeMult_nonneg hnonneg
  refine ⟨Finset.sum_nonneg fun m _ => hterm m, ?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => hterm m

/-- Key exact split identity: for `q ∉ T` and `0 ≤ x`,
`A(T, x) = Z(T, q, x) + w_G(q) * Z(T, q, x / q)`. -/
theorem A_sum_split (S : PrimeSet) (a : ℝ) (T : PrimeSet) {q : Nat.Primes}
    (hqT : q ∉ T) {x : ℝ} (hx : 0 ≤ x) :
    A_sum G S a T x =
      Z_sum G S a T q x + (localWeight G S q : ℝ) * Z_sum G S a T q (x / q.val) := by
  let f := sievePrimeWeight G S a T
  have hfq : f q = (localWeight G S q : ℝ) := by simp [f, sievePrimeWeight, hqT]
  unfold A_sum Z_sum
  change ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, sqfreeMult f m =
    (∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => ¬ q.val ∣ m), sqfreeMult f m) +
    (localWeight G S q : ℝ) *
      ∑ k ∈ (Finset.Icc 1 ⌊x / q.val⌋₊).filter (fun k => ¬ q.val ∣ k), sqfreeMult f k
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) (fun m => ¬ q.val ∣ m)]
  congr 1
  rw [← hfq, Finset.mul_sum]
  -- Split `q ∣ m` into `q^2 ∣ m` (zero since not squarefree) and `m = q * k` with `¬ q ∣ k`.
  have hsub :
      ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => ¬ ¬ q.val ∣ m), sqfreeMult f m =
      ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => q.val ∣ m ∧ ¬ (q.val * q.val) ∣ m),
        sqfreeMult f m := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, not_not.mpr hm.2.1⟩
    · intro m hm hnot
      simp only [Finset.mem_filter, not_not] at hm hnot
      have hqq : q.val * q.val ∣ m := by
        by_contra h
        exact hnot ⟨hm.1, hm.2, h⟩
      have hnsq : ¬ Squarefree m := fun hsq =>
        q.property.not_isUnit (hsq q.val hqq)
      simp [sqfreeMult, hnsq]
  rw [hsub]
  have hqpos : (0 : ℝ) < q.val := by exact_mod_cast q.property.pos
  have hfloor : ∀ k : ℕ, k ≤ ⌊x / q.val⌋₊ ↔ q.val * k ≤ ⌊x⌋₊ := by
    intro k
    rw [Nat.le_floor_iff (div_nonneg hx hqpos.le), Nat.le_floor_iff hx,
        le_div_iff₀ hqpos, mul_comm (k : ℝ)]
    norm_cast
  symm
  refine Finset.sum_bij (fun k _ => q.val * k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    refine ⟨⟨?_, (hfloor k).mp hk.1.2⟩, dvd_mul_right q.val k, ?_⟩
    · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero q.property.ne_zero (by omega))
    · intro hqq
      exact hk.2 ((mul_dvd_mul_iff_left q.property.ne_zero).mp hqq)
  · intro k₁ _ k₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left q.property.pos heq
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨k, rfl⟩ := hm.2.1
    refine ⟨k, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, (hfloor k).mpr hm.1.2⟩, ?_⟩
    · exact Nat.one_le_iff_ne_zero.mpr (fun hk0 => by simp [hk0] at hm)
    · intro hqk
      exact hm.2.2 (mul_dvd_mul_left q.val hqk)
  · intro k hk
    simp only [Finset.mem_filter] at hk
    exact (sqfreeMult_mul_prime hk.2).symm

/-- Exact insertion identity: for `q ∉ T` and `0 ≤ x`,
`A(insert q T, x) = A(T, x) - a * Z(T, q, x / q)`. -/
theorem A_sum_insert (S : PrimeSet) (a : ℝ) (T : PrimeSet) {q : Nat.Primes}
    (hqT : q ∉ T) {x : ℝ} (hx : 0 ≤ x) :
    A_sum G S a (insert q T) x =
      A_sum G S a T x - a * Z_sum G S a T q (x / q.val) := by
  let f₁ := sievePrimeWeight G S a (insert q T)
  let f₂ := sievePrimeWeight G S a T
  have heq : ∀ r : Nat.Primes, r ≠ q → f₁ r = f₂ r := by
    intro r hr
    simp [f₁, f₂, sievePrimeWeight, hr]
  have hfq₁ : f₁ q = (localWeight G S q : ℝ) - a := by
    simp [f₁, sievePrimeWeight]
  have hZeq : ∀ y : ℝ,
      ∑ k ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun k => ¬ q.val ∣ k), sqfreeMult f₁ k =
      Z_sum G S a T q y := by
    intro y
    refine Finset.sum_congr rfl fun k hk => ?_
    exact sqfreeMult_congr_of_not_dvd (Finset.mem_filter.mp hk).2 heq
  -- Repeat the exact split for `f₁` (whose weight at `q` is `w_G(q) - a`).
  have hsplit₁ :
      A_sum G S a (insert q T) x =
        Z_sum G S a T q x + ((localWeight G S q : ℝ) - a) * Z_sum G S a T q (x / q.val) := by
    unfold A_sum
    change ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, sqfreeMult f₁ m = _
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) (fun m => ¬ q.val ∣ m)]
    rw [hZeq x, ← hfq₁]
    congr 1
    rw [← hZeq (x / q.val), Finset.mul_sum]
    have hsub :
        ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => ¬ ¬ q.val ∣ m), sqfreeMult f₁ m =
        ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => q.val ∣ m ∧ ¬ (q.val * q.val) ∣ m),
          sqfreeMult f₁ m := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, not_not.mpr hm.2.1⟩
      · intro m hm hnot
        simp only [Finset.mem_filter, not_not] at hm hnot
        have hqq : q.val * q.val ∣ m := by
          by_contra h
          exact hnot ⟨hm.1, hm.2, h⟩
        have hnsq : ¬ Squarefree m := fun hsq =>
          q.property.not_isUnit (hsq q.val hqq)
        simp [sqfreeMult, hnsq]
    rw [hsub]
    have hqpos : (0 : ℝ) < q.val := by exact_mod_cast q.property.pos
    have hfloor : ∀ k : ℕ, k ≤ ⌊x / q.val⌋₊ ↔ q.val * k ≤ ⌊x⌋₊ := by
      intro k
      rw [Nat.le_floor_iff (div_nonneg hx hqpos.le), Nat.le_floor_iff hx,
          le_div_iff₀ hqpos, mul_comm (k : ℝ)]
      norm_cast
    symm
    refine Finset.sum_bij (fun k _ => q.val * k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨⟨?_, (hfloor k).mp hk.1.2⟩, dvd_mul_right q.val k, ?_⟩
      · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero q.property.ne_zero (by omega))
      · intro hqq
        exact hk.2 ((mul_dvd_mul_iff_left q.property.ne_zero).mp hqq)
    · intro k₁ _ k₂ _ heqk
      exact Nat.eq_of_mul_eq_mul_left q.property.pos heqk
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨k, rfl⟩ := hm.2.1
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, (hfloor k).mpr hm.1.2⟩, ?_⟩
      · exact Nat.one_le_iff_ne_zero.mpr (fun hk0 => by simp [hk0] at hm)
      · intro hqk
        exact hm.2.2 (mul_dvd_mul_left q.val hqk)
    · intro k hk
      simp only [Finset.mem_filter] at hk
      exact (sqfreeMult_mul_prime hk.2).symm
  rw [hsplit₁, A_sum_split G S a T hqT hx]
  ring

end Weights

end ECPoints.Conductor

#print axioms ECPoints.Conductor.tau_pos
#print axioms ECPoints.Conductor.tau_strict_lt_of_lt
#print axioms ECPoints.Conductor.sum_totient_cyclicSubgroups
#print axioms ECPoints.Conductor.localWeight_eq_card_sub_one
#print axioms ECPoints.Conductor.A_sum_split
#print axioms ECPoints.Conductor.A_sum_insert
