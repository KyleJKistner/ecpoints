import Bridge.HaarFiniteHit

/-!
# Reading and reconstructing a squarefree tame sample

Extend the label function by the identity away from the prime factors
of the conductor. This total function determines the sample, including
its modulus, and avoids transports between different factor types.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
namespace ECPoints.PowerLocal.Split
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open scoped Classical

/-- Product of the distinct primes in a support. -/
def modulus (U : PrimeSet) : ℕ := ∏ q ∈ U, q.val

theorem modulus_pos (U : PrimeSet) : 0 < modulus U :=
  Finset.prod_pos fun q _ => q.property.pos

theorem modulus_squarefree (U : PrimeSet) : Squarefree (modulus U) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro q _ r _ h
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes q.property r.property).mpr
      (fun he => h (Subtype.ext he)))
  · exact fun q _ => q.property.squarefree

theorem factors_modulus (U : PrimeSet) :
    (modulus U).primeFactors = U.image (fun q => q.val) := by
  have he : modulus U = ∏ a ∈ U.image (fun q => q.val), a :=
    (Finset.prod_image (f := fun a : ℕ => a) (fun _ _ _ _ h => Subtype.ext h)).symm
  rw [he]
  apply Nat.primeFactors_prod
  intro a ha
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ha
  exact q.property

theorem mem_factors_modulus (U : PrimeSet) (q : Nat.Primes) :
    q.val ∈ (modulus U).primeFactors ↔ q ∈ U := by
  rw [factors_modulus, Finset.mem_image]
  exact ⟨fun ⟨_, hr, he⟩ => (Subtype.ext he : _ = q) ▸ hr, fun h => ⟨q, h, rfl⟩⟩

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {X : ℝ}

def support (x : Sample G S X) : PrimeSet := x.1.val.primeFactors.attach.image prime

theorem mem_support (x : Sample G S X) (q : Nat.Primes) :
    q ∈ support x ↔ q.val ∈ x.1.val.primeFactors := by
  rw [support, Finset.mem_image]
  constructor
  · rintro ⟨r, _, rfl⟩
    exact r.property
  · intro h
    exact ⟨⟨q.val, h⟩, Finset.mem_attach _ _, rfl⟩

theorem modulus_support (x : Sample G S X) : modulus (support x) = x.1.val := by
  unfold modulus support
  have hi : Function.Injective (@prime x.1.val) := by
    intro a b h
    exact Subtype.ext (congrArg (fun q : Nat.Primes => q.val) h)
  rw [Finset.prod_image hi.injOn]
  exact (Finset.prod_attach x.1.val.primeFactors (fun a => a)).trans
    (Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp x.1.property).2)

theorem sample_le (x : Sample G S X) : (x.1.val : ℝ) ≤ X := by
  have h := Finset.mem_Icc.mp (Finset.mem_filter.mp x.1.property).1
  exact (Nat.le_floor_iff' (Nat.ne_of_gt h.1)).mp h.2

/-- The recorded tame label at q, with value 1 when the factor is absent. -/
def value (x : Sample G S X) (q : Nat.Primes) : G :=
  if h : q.val ∈ x.1.val.primeFactors then (x.2 ⟨q.val, h⟩).val else 1

theorem value_factor (x : Sample G S X) (q : ↥x.1.val.primeFactors) :
    value x (prime q) = (x.2 q).val := dite_eq_left q.property

theorem value_label (x : Sample G S X) {q : Nat.Primes} (h : q ∈ support x) :
    value x q ∈ labels G S q := by
  have hq := (mem_support x q).mp h
  rw [value, dite_eq_left hq]
  exact (x.2 ⟨q.val, hq⟩).property

theorem value_off (x : Sample G S X) {q : Nat.Primes} (h : q ∉ support x) :
    value x q = 1 := dite_eq_right (mt (mem_support x q).mpr h)

theorem outside (x : Sample G S X) {q : Nat.Primes} (h : q ∈ support x) : q ∉ S :=
  (label_mem x ⟨q.val, (mem_support x q).mp h⟩).1

theorem value_ne_one_iff (x : Sample G S X) (q : Nat.Primes) :
    value x q ≠ 1 ↔ q ∈ support x := by
  refine ⟨fun h => by_contra fun hn => h (value_off x hn), ?_⟩
  intro h
  have hv := value_label x h
  rw [labels, ite_eq_right (outside x h)] at hv
  exact (Finset.mem_filter.mp hv).2.1

theorem ext {x y : Sample G S X} (h : ∀ q, value x q = value y q) : x = y := by
  have hs : support x = support y := by
    ext q
    rw [← value_ne_one_iff, ← value_ne_one_iff, h]
  have he : x.1 = y.1 := Subtype.ext
    ((modulus_support x).symm.trans ((congrArg modulus hs).trans (modulus_support y)))
  obtain ⟨a, v⟩ := x
  obtain ⟨b, w⟩ := y
  change a = b at he
  subst b
  apply congrArg (Sigma.mk a)
  funext q
  apply Subtype.ext
  simpa only [value_factor] using h (prime q)

/-- Build a sample from a supported tuple of allowed labels. -/
def ofSupport (U : PrimeSet) (v : Nat.Primes → G)
    (hv : ∀ q ∈ U, v q ∈ labels G S q) (hb : (modulus U : ℝ) ≤ X) : Sample G S X :=
  ⟨⟨modulus U, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨modulus_pos U, Nat.le_floor hb⟩,
      modulus_squarefree U⟩⟩,
    fun q => ⟨v (prime q), hv (prime q) ((mem_factors_modulus U (prime q)).mp q.property)⟩⟩

theorem support_ofSupport (U : PrimeSet) (v : Nat.Primes → G)
    (hv : ∀ q ∈ U, v q ∈ labels G S q) (hb : (modulus U : ℝ) ≤ X) :
    support (ofSupport U v hv hb) = U := by
  ext q
  exact (mem_support _ q).trans (mem_factors_modulus U q)

theorem value_ofSupport (U : PrimeSet) (v : Nat.Primes → G)
    (hv : ∀ q ∈ U, v q ∈ labels G S q) (hb : (modulus U : ℝ) ≤ X) (q : Nat.Primes) :
    value (ofSupport U v hv hb) q = if q ∈ U then v q else 1 := by
  by_cases h : q ∈ U
  · rw [ite_eq_left h]
    exact value_factor (ofSupport U v hv hb) ⟨q.val, (mem_factors_modulus U q).mpr h⟩
  · rw [ite_eq_right h]
    exact value_off _ (by rwa [support_ofSupport])

end ECPoints.PowerLocal.Split
