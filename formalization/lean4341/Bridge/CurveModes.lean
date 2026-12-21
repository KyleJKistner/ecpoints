import Bridge.CurveRadical

/-!
# One Fourier mode for the conditional Frobenius tests

Record the product of the Kummer coordinates, with arbitrary natural
exponents, using only one radical. The statements hold for an arbitrary
finite M over the chosen cyclotomic base. No independence among the
coordinates, the cocycles or the old field is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef
open NumberField IntermediateField Module
open ECPoints ECPoints.Curve ECPoints.Curve.Record


namespace ECPoints.Curve.Record.Mode

variable (p : Nat.Primes) (k : ℕ) (B : Finset Nat.Primes) (u : Nat.Primes → ℕ)

def root (r : Nat.Primes) : QB :=
  (IsAlgClosed.exists_pow_nat_eq (r.val : QB) (pow_pos p.property.pos k)).choose

theorem root_pow (r : Nat.Primes) : root p k r ^ (p.val ^ k) = (r.val : QB) :=
  (IsAlgClosed.exists_pow_nat_eq (r.val : QB) (pow_pos p.property.pos k)).choose_spec

def radicand := ∏ r ∈ B, r.val ^ u r
def radical := ∏ r ∈ B, root p k r ^ u r

theorem radical_pow : radical p k B u ^ (p.val ^ k) = (radicand B u : QB) := by
  rw [radical, ← Finset.prod_pow, radicand, Nat.cast_prod]
  exact Finset.prod_congr rfl (fun r _ => by rw [pow_right_comm, root_pow, Nat.cast_pow])

theorem radical_ne : radical p k B u ≠ 0 := by
  intro h
  have hpos : 0 < radicand B u :=
    Finset.prod_pos (fun r _ => pow_pos r.property.pos _)
  have he := radical_pow p k B u
  rw [h,zero_pow (pow_ne_zero _ p.property.ne_zero)] at he
  exact Nat.cast_ne_zero.mpr hpos.ne' he.symm

theorem support (q : Nat.Primes) (h : q.val ∣ radicand B u) : q ∈ B := by
  obtain ⟨r,hr,hd⟩ := ((Nat.prime_iff.mp q.property).dvd_finsetProd_iff _).mp h
  have he : q = r := Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property r.property).mp
    (q.property.dvd_of_dvd_pow hd))
  exact he.symm ▸ hr

/-- The algebraic value of the Fourier mode. On the subgroup fixing
μ_{p^k} this is a character. It makes sense for every element of GQ. -/
def value (g : GQ) : QB := ∏ r ∈ B, (g (root p k r) / root p k r) ^ u r

theorem value_eq (g : GQ) : value p k B u g =
    g (radical p k B u) / radical p k B u := by
  simp only [value, radical,div_pow,Finset.prod_div_distrib,map_prod,map_pow]

variable (M : IntermediateField ℚ QB)

abbrev field := withRoot M (radical p k B u)
theorem le_field : M ≤ field p k B u M := root_le _ _

/-- Equality in the quotient recording M and this one mode is exactly
equality on the old field together with equality of this character. -/
theorem factors (g h : GQ) :
    g⁻¹ * h ∈ (field p k B u M).fixingSubgroup ↔
      g⁻¹ * h ∈ M.fixingSubgroup ∧ value p k B u g = value p k B u h := by
  rw [field,fixing_root, value_eq,value_eq,div_left_inj' (radical_ne p k B u)]
  apply and_congr_right
  intro _
  constructor
  · intro e
    rw [← e,← AlgEquiv.mul_apply,← mul_assoc,mul_inv_cancel,one_mul]
    rw [e]
  · intro e
    rw [AlgEquiv.mul_apply,← e,← AlgEquiv.mul_apply,inv_mul_cancel]
    rfl


theorem finite [FiniteDimensional ℚ M] : FiniteDimensional ℚ (field p k B u M) :=
  root_finite _ _

/-- Rational ramification support of one Fourier mode. -/
theorem unram [NumberField M] [NumberField (field p k B u M)] (q : Nat.Primes)
    (hne : q ≠ p) (hB : q ∉ B) (hu : Unram M q) :
    Unram (field p k B u M) q :=
  root_unram _ _ (radical_pow p k B u) _ hu (other_ndvd hne.symm k) (mt (support B u q) hB)

variable (n : ℕ) (hk : k ≤ n+1)

def character (hk : k ≤ n+1) :
    (cut (level p n)).fixingSubgroup →* rootsOfUnity (p.val ^ k) QB :=
  rootChar _ _ (level_roots p n k hk) (radical_pow p k B u) (radical_ne p k B u)

theorem character_eq (hk : k ≤ n+1) (g : (cut (level p n)).fixingSubgroup) :
    ((character p k B u n hk g).val : QB) = value p k B u g.val :=
  (value_eq p k B u g.val).symm

variable (h : cut (level p n) ≤ M)

include hk in
theorem galois (hg : relativeGalois h) :
    relativeGalois (h.trans (le_field p k B u M)) :=
  level_root_galois p n k h hk _ (radical_pow p k B u) (radical_ne p k B u) hg

include hk h in
theorem power [FiniteDimensional ℚ M] :
    ∃ i ≤ k, relativeFinrank (le_field p k B u M) = p.val ^ i :=
  level_root_power p n k hk _ (radical_pow p k B u) (radical_ne p k B u) h

variable {b D : ℕ} (hb : n+1 ≤ b) (hd : relativeFinrank h ≤ D)

include hk hb hd in
theorem degree [FiniteDimensional ℚ M] :
    relativeFinrank (h.trans (le_field p k B u M)) ≤ p.val ^ b * D :=
  level_root_degree p n k h hk _ (radical_pow p k B u) (radical_ne p k B u) hb hd

/-- The paper's uniform absolute degree cap. -/
def cap (b D : ℕ) := p.val ^ (b-1) * (p.val - 1) * (p.val ^ b * D)

include hk hb hd in
theorem absolute_degree [FiniteDimensional ℚ M] :
    finrank ℚ (field p k B u M) ≤ cap p b D := by
  rw [← over_mul (h.trans (le_field p k B u M)),level_degree]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p.property.pos (show n ≤ b - 1 by omega)))
    (degree p k B u M n hk h hb hd)

include hk hb hd in
/-- Every subfield, with no normality hypotheses on it or on M,
satisfies the two estimates used in the exceptional-field sieve. -/
theorem subfield [NumberField M] (S : Finset Nat.Primes) (hp : p ∈ S) (P : ℕ)
    (hB : ∀ q ∈ B, q ∈ S ∨ q.val ∣ P)
    (hu : ∀ q ∉ S, ¬ q.val ∣ P → Unram M q)
    (K : IntermediateField ℚ QB) [NumberField K] (ht : K ≤ field p k B u M) :
    let d := cap p b D
    Discriminant.radical S K ∣ P ∧
      (discr K).natAbs ≤ (d.factorial * ∏ r ∈ S, r.val) ^ d * (Discriminant.radical S K) ^ d := by
  let _ := finite p k B u M
  let _ := NumberField.of_module_finite ℚ (field p k B u M)
  apply Discriminant.subfield S K _ (inclusion ht) (absolute_degree p k B u M n hk h hb hd)
  intro q hq hn
  exact unram p k B u M q (fun e => hq (e.symm ▸ hp))
    (fun hq' => hn ((hB q hq').resolve_left hq)) (hu q hq hn)


include hk hb hd in
theorem discriminant [NumberField M] [NumberField (field p k B u M)]
    (S : Finset Nat.Primes) (hp : p ∈ S) (P : ℕ)
    (hB : ∀ q ∈ B, q ∈ S ∨ q.val ∣ P)
    (hu : ∀ q ∉ S, ¬ q.val ∣ P → Unram M q)
    {X : ℕ} (h₀ : 0 < P) (hX : P ≤ X ^ 2) :
    let d := cap p b D
    (discr (field p k B u M)).natAbs ≤
      (d.factorial * ∏ r ∈ S, r.val) ^ d * X ^ (2 * d) := by
  obtain ⟨he,hd'⟩ := subfield p k B u M n hk h hb hd S hp P hB hu _ le_rfl
  dsimp only
  rw [pow_mul X]
  exact hd'.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left ((Nat.le_of_dvd h₀ he).trans hX) _))

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
variable (hM : cut (joint E p (level p n)) ≤ M)
    (hpow : ∃ r : ℕ, relativeFinrank hM = p.val ^ r)

include hk hpow in
theorem over_joint [FiniteDimensional ℚ M] :
    ∃ r : ℕ, relativeFinrank (hM.trans (le_field p k B u M)) = p.val ^ r := by
  let _ := (cut_galois _ (joint_lc E p _ (level_lc p n))).1
  obtain ⟨i,_,hi⟩ := power p k B u M n hk
    ((abelian_le_joint E p _ (level_lc p n)).trans hM)
  exact power_trans p hM (le_field p k B u M) hpow ⟨i,hi⟩

include hk hpow in
theorem descent [FiniteDimensional ℚ M] {L : IntermediateField ℚ QB}
    (hL : cut (level p n) ≤ L) (hLF : L ≤ field p k B u M)
    (hdeg : ¬ p.val ∣ relativeFinrank hL) :
    L ≤ torsionField E p ⊔ cut (level p n) := by
  let _ := (cut_galois _ (level_lc p n)).1
  obtain ⟨_,_⟩ := cut_galois _ (joint_lc E p _ (level_lc p n))
  rw [← joint_field E p _ (level_lc p n)]
  exact prime_to_p_subfield p (abelian_le_joint E p _ (level_lc p n)) _ hL hLF
    (over_joint p k B u M n hk E hM hpow) hdeg

end ECPoints.Curve.Record.Mode
#print axioms ECPoints.Curve.Record.Mode.factors
#print axioms ECPoints.Curve.Record.Mode.character_eq
#print axioms ECPoints.Curve.Record.Mode.galois
#print axioms ECPoints.Curve.Record.Mode.degree
#print axioms ECPoints.Curve.Record.Mode.subfield
#print axioms ECPoints.Curve.Record.Mode.discriminant
#print axioms ECPoints.Curve.Record.Mode.descent
