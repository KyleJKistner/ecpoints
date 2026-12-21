import Bridge.CurveModes

/-!
# Relative ramification support in the sampling lemma

Translate the hypothesis on all primes of the cyclotomic base to the
rational support used in the absolute-discriminant estimate. The upper
field M need only be Galois over this base in the mode application.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef
open NumberField IntermediateField Module
open ECPoints ECPoints.Curve ECPoints.Curve.Record


namespace ECPoints.Curve.Record

theorem unram_tower (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M]
    [Algebra K M] (q : Nat.Primes) (hk : Unram K q) :
    Unram M q ↔ ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q.LiesOver (Ideal.span {(q.val : ℤ)}) →
      Algebra.IsUnramifiedIn (𝓞 M) Q := by
  rw [Discriminant.unram_iff] at hk ⊢
  constructor
  · intro h Q _ hl P hp hPQ
    let _ := h P hp (Ideal.LiesOver.trans P Q _)
    exact Algebra.IsUnramifiedAt.of_restrictScalars ℤ P
  · intro h P hp hl
    let Q := P.under (𝓞 K)
    have hq : Q.IsPrime := inferInstance
    have ho : Q.LiesOver (Ideal.span {(q.val : ℤ)}) := Ideal.LiesOver.tower_bot P Q _
    let _ := hk Q hq ho
    let _ := h Q hq ho P hp inferInstance
    exact Algebra.IsUnramifiedAt.comp Q P

variable {K M : IntermediateField ℚ QB}

/-- At every prime of K over q, M/K is unramified. -/
def relativeUnram (h : K ≤ M) (q : Nat.Primes) : Prop :=
  let _ := (inclusion h).toAlgebra
  ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q.LiesOver (Ideal.span {(q.val : ℤ)}) →
    Algebra.IsUnramifiedIn (𝓞 M) Q

theorem relative_iff (p : Nat.Primes) (n : ℕ) [NumberField M]
    (h : cut (level p n) ≤ M) (q : Nat.Primes) (hne : q ≠ p) :
    relativeUnram h q ↔ Unram M q := by
  let K := cut (level p n)
  let _ := (cut_galois _ (level_lc p n)).1
  let _ := NumberField.of_module_finite ℚ K
  let _ := (inclusion h).toAlgebra
  apply (unram_tower K M q _).symm
  apply (unram_iff_ker _ (level_lc p n) q).mpr
  exact fun _ hg => level_unram p q n hne hg


namespace Mode

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n k : ℕ) (B : Finset Nat.Primes) (u : Nat.Primes → ℕ)
    (M : IntermediateField ℚ QB) [NumberField M]

theorem numberField : NumberField (field p k B u M) :=
  let _ := finite p k B u M
  NumberField.of_module_finite ℚ _

/-- All field-theoretic estimates for a single mode. The exponent k can
be zero, B can be empty, and the old field need not be Galois over ℚ. -/
theorem sampling {b D : ℕ} (hk : k ≤ n+1) (hb : n+1 ≤ b)
    (h : cut (level p n) ≤ M) (hg : relativeGalois h) (hd : relativeFinrank h ≤ D)
    (hj : cut (joint E p (level p n)) ≤ M)
    (hj' : ∃ r : ℕ, relativeFinrank hj = p.val ^ r)
    (S : Finset Nat.Primes) (hp : p ∈ S) (P : ℕ)
    (hB : ∀ q ∈ B, q ∈ S ∨ q.val ∣ P)
    (hu : ∀ q ∉ S, ¬ q.val ∣ P → relativeUnram h q) :
    let F := field p k B u M
    let hf := le_field p k B u M
    let _ : NumberField F := numberField p k B u M
    let d := cap p b D
    relativeGalois (h.trans hf) ∧
    relativeFinrank (h.trans hf) ≤ p.val ^ b * D ∧
    finrank ℚ F ≤ d ∧
    (∃ r : ℕ, relativeFinrank (hj.trans hf) = p.val ^ r) ∧
    (∀ q ∉ S, ¬ q.val ∣ P → relativeUnram (h.trans hf) q) ∧
    (∀ U : IntermediateField ℚ QB, ∀ [NumberField U], U ≤ F →
      Discriminant.radical S U ∣ P ∧
      (discr U).natAbs ≤ (d.factorial * ∏ r ∈ S, r.val) ^ d * (Discriminant.radical S U) ^ d) ∧
    (∀ X : ℕ, 0 < P → P ≤ X ^ 2 →
      (discr F).natAbs ≤ (d.factorial * ∏ r ∈ S, r.val) ^ d * X ^ (2 * d)) := by
  let _ := numberField p k B u M
  have huv : ∀ q ∉ S, ¬ q.val ∣ P → Unram M q := by
    intro q hq hq'
    exact (relative_iff p n h q (fun e => hq (e.symm ▸ hp))).mp (hu q hq hq')
  refine ⟨galois p k B u M n hk h hg, degree p k B u M n hk h hb hd,
    absolute_degree p k B u M n hk h hb hd, over_joint p k B u M n hk E hj hj', ?_,
    fun U _ hU => subfield p k B u M n hk h hb hd S hp P hB huv U hU,
    fun _ h₀ hX => discriminant p k B u M n hk h hb hd S hp P hB huv h₀ hX⟩
  intro q hq hn
  have he : q ≠ p := fun e => hq (e.symm ▸ hp)
  exact (relative_iff p n _ q he).mpr (unram p k B u M q he
    (fun hq' => hn ((hB q hq').resolve_left hq)) (huv q hq hn))

/-- The exceptional-root threshold on all mode fields simultaneously.
No degree bound, size restriction on B, support or normality of M enters. -/
theorem exceptional (hp : 3 ≤ p.val) (b : ℕ)
    (exc : ℕ → IntermediateField ℚ QB → Prop)
    (β : ℕ → IntermediateField ℚ QB → ℝ)
    (hβ : ∀ n U, exc n U → β n U < 1) :
    ∃ H₀ : ℝ, ∀ H ≥ H₀, ∀ n < b, ∀ k ≤ n+1, ∀ (B : Finset Nat.Primes) (u : Nat.Primes → ℕ),
      ∀ (M : IntermediateField ℚ QB) [FiniteDimensional ℚ M]
      (hj : cut (joint E p (level p n)) ≤ M),
      (∃ r : ℕ, relativeFinrank hj = p.val ^ r) →
      ∀ (U : IntermediateField ℚ QB) (hU : cut (level p n) ≤ U),
      U ≤ field p k B u M → relativeFinrank hU = 2 → exc n U →
      1 / (40 * Real.sqrt (Real.log H)) ≤ 1 - β n U := by
  obtain ⟨H₀,h⟩ := exceptional_gap E p hp b exc β hβ
  refine ⟨H₀,fun H hH n hn k hk B u M _ hj hpow =>
    h H hH n hn _ _ (over_joint p k B u M n hk E hj hpow)⟩


theorem old_numberField {ι : Type*} [Fintype ι] (z : ι → Cycle E p) :
    NumberField (fieldOf E p (level p n) z) := by
  let _ := (Record.galois E p _ z (level_lc p n)).1
  exact NumberField.of_module_finite ℚ _

/-- Direct specialization to the genuine recording field. None of the
image, irreducibility or independence hypotheses is needed for these
upper bounds. -/
theorem recording {ι : Type*} [Fintype ι] (z : ι → Cycle E p)
    {b : ℕ} (hk : k ≤ n+1) (hb : n+1 ≤ b)
    (S : Finset Nat.Primes) (hp : p ∈ S)
    (hr : ∀ q ∉ S, ∀ g ∈ inertia q, residual E p (loc q g) = 1)
    (P : ℕ) (hB : ∀ q ∈ B, q ∈ S ∨ q.val ∣ P)
    (hz : ∀ q ∉ S, ¬ q.val ∣ P → ∀ i, UnramClass E p q (z i)) :
    let M := fieldOf E p (level p n) z
    let _ : NumberField M := old_numberField E p n z
    let h := abelian_le E p _ z (level_lc p n)
    let hj := joint_le E p _ z (level_lc p n)
    let F := field p k B u M
    let hf := le_field p k B u M
    let _ : NumberField F := numberField p k B u M
    let D := Nat.card (Delta E p) * p.val ^ (2 * Fintype.card ι)
    let d := cap p b D
    relativeGalois (h.trans hf) ∧
    relativeFinrank (h.trans hf) ≤ p.val ^ b * D ∧
    finrank ℚ F ≤ d ∧
    (∃ r : ℕ, relativeFinrank (hj.trans hf) = p.val ^ r) ∧
    (∀ q ∉ S, ¬ q.val ∣ P → relativeUnram (h.trans hf) q) ∧
    (∀ U : IntermediateField ℚ QB, ∀ [NumberField U], U ≤ F →
      Discriminant.radical S U ∣ P ∧
      (discr U).natAbs ≤ (d.factorial * ∏ r ∈ S, r.val) ^ d * (Discriminant.radical S U) ^ d) ∧
    (∀ X : ℕ, 0 < P → P ≤ X ^ 2 →
      (discr F).natAbs ≤ (d.factorial * ∏ r ∈ S, r.val) ^ d * X ^ (2 * d)) := by
  let _ := old_numberField E p n z
  let _ := (Record.galois E p _ z (level_lc p n)).2
  let h := abelian_le E p _ z (level_lc p n)
  apply sampling E p n k B u _ hk hb h (relativeGalois_of_absolute h)
    (level_bound E p n z) _ (field_power E p _ z (level_lc p n)) S hp P hB
  intro q hq hq'
  have he : q ≠ p := fun e => hq (e.symm ▸ hp)
  exact (relative_iff p n h q he).mpr
    ((level_unram_iff E p q z n he (hr q hq)).mpr (hz q hq hq'))

end Mode

end ECPoints.Curve.Record
#print axioms ECPoints.Curve.Record.unram_tower
#print axioms ECPoints.Curve.Record.relative_iff
#print axioms ECPoints.Curve.Record.Mode.sampling
#print axioms ECPoints.Curve.Record.Mode.exceptional
#print axioms ECPoints.Curve.Record.Mode.recording
