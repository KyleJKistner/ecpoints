import Bridge.PowerReplacementSparseRates

/-!
# The exceptional-field family and the conductor exclusion event

The bounded-degree number field itself is the index. Its discriminant is exact.
The family is independent of the variable conductor, cutoff and test field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 130000
namespace ECPoints.Exclusion.Sparse
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North
open Selmer.Support
open scoped Classical Topology

variable (D : ℕ) (S : Finset Nat.Primes) (bad : IntermediateField ℚ QB → Prop)
    (hD : 2 ≤ D)

def familyAt (ε : ℝ) (hε : ε < 1 / ((12 * D : ℕ) : ℝ)) (h : LOS D ε bad) :
    BadFields (Fields D) (good S) where
  bad K := bad K.val
  support := marks S
  disc := absDisc
  D := D
  B := constant D S
  K := 1
  start := (start_exists hD hε h).choose
  degree_pos := by omega
  const_pos := constant_pos S D
  count_nonneg := zero_le_one
  primes K _ := marks_ok S K
  discriminant K _ := disc_bound S K
  sparse Y hy := by
    refine ⟨window D bad Y,?_,fun K hb hk => (mem_window bad Y K).mpr ⟨hb,hk.le⟩⟩
    simpa only [one_pow,one_mul] using (start_exists hD hε h).choose_spec Y hy

variable (h : LOS D (epsilon D) bad)

/-- The family used with the specific exponent `1/(24D)`. -/
def family : BadFields (Fields D) (good S) :=
  familyAt D S bad hD (epsilon D) (epsilon_lt hD) h

variable {T P : ℕ}

theorem hit_at_iff {ε : ℝ} (hε : ε < 1 / ((12 * D : ℕ) : ℝ)) (h' : LOS D ε bad) :
    hit (familyAt D S bad hD ε hε h') T P ↔
      ∃ K : IntermediateField ℚ QB, ∃ _ : NumberField K,
        IsGalois ℚ K ∧ finrank ℚ K ≤ D ∧ bad K ∧
        T ≤ (discr K).natAbs ∧ Discriminant.radical S K ∣ P := by
  constructor
  · rintro ⟨K,hb,hd,hs⟩
    let _ := K.property.1
    refine ⟨K.val,K.property.1,K.property.2.1,K.property.2.2,hb,hd,?_⟩
    rw [← show rad (marks S K) = Discriminant.radical S K.val from marks_rad S K]
    exact hs
  · rintro ⟨K,nK,gK,deg,hb,hd,hs⟩
    let L : Fields D := ⟨K,nK,gK,deg⟩
    refine ⟨L,hb,hd,?_⟩
    change rad (marks S L) ∣ P
    rw [show rad (marks S L) = Discriminant.radical S K from marks_rad S L]
    exact hs

theorem hit_iff :
    hit (family D S bad hD h) T P ↔
      ∃ K : IntermediateField ℚ QB, ∃ _ : NumberField K,
        IsGalois ℚ K ∧ finrank ℚ K ≤ D ∧ bad K ∧
        T ≤ (discr K).natAbs ∧ Discriminant.radical S K ∣ P :=
  hit_at_iff D S bad hD (epsilon_lt hD) h

theorem hit_of (K : IntermediateField ℚ QB) [NumberField K] [IsGalois ℚ K]
    (deg : finrank ℚ K ≤ D) (hb : bad K) (hd : T ≤ (discr K).natAbs)
    (hs : Discriminant.radical S K ∣ P) : hit (family D S bad hD h) T P :=
  (hit_iff D S bad hD h).mpr ⟨K,inferInstance,inferInstance,deg,hb,hd,hs⟩

/-- Screening all fields at once controls every Galois subfield in any later test. -/
theorem subfield_small (hn : ¬ hit (family D S bad hD h) T P)
    {L : IntermediateField ℚ QB} [NumberField L] (deg : finrank ℚ L ≤ D)
    {K : IntermediateField ℚ QB} [NumberField K] [IsGalois ℚ K]
    (hkl : K ≤ L) (hb : bad K) (hs : Discriminant.radical S K ∣ P) :
    (discr K).natAbs < T := by
  have hd : finrank ℚ K ≤ finrank ℚ L := LinearMap.finrank_le_finrank_of_injective
    (f := (IntermediateField.inclusion hkl).toLinearMap) (IntermediateField.inclusion hkl).injective
  exact lt_of_not_ge fun he => hn (hit_of D S bad hD h K (hd.trans deg) hb he hs)

end ECPoints.Exclusion.Sparse

#print axioms ECPoints.Exclusion.Sparse.familyAt
#print axioms ECPoints.Exclusion.Sparse.family
#print axioms ECPoints.Exclusion.Sparse.hit_at_iff
#print axioms ECPoints.Exclusion.Sparse.hit_iff
#print axioms ECPoints.Exclusion.Sparse.hit_of
#print axioms ECPoints.Exclusion.Sparse.subfield_small
