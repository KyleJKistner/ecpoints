import Bridge.CurveDescent
import Bridge.CurveDiscriminant
import Bridge.Ramification

/-!
# Inertia and discriminant support for the actual recording extension

Translate the OpenAI place count for inertia on embeddings into Mathlib's
ideal-theoretic criterion. For a normal field it suffices to check the one
chosen embedding at each rational prime. Combine this with good reduction
of E and unramified cocycle restrictions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef
open NumberField IntermediateField Module
open ECPoints ECPoints.Curve ECPoints.Curve.Record

namespace ECPoints.Curve.Record

section General

/-- Trivial inertia on every embedding is equivalent to the usual
discriminant criterion, without a Galois hypothesis. -/
theorem glass_iff_unram (K : Type) [Field K] [NumberField K] (q : Nat.Primes) :
    Seed.Glassy K q ↔ Unram K q := by
  rw [Discriminant.unram_iff, Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  constructor
  · intro h P hP hq
    have hn : Ideal.span {(q.val : ℤ)} ≠ ⊥ :=
      mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr q.property.ne_zero)
    let v : Seed.V K := ⟨P,hP,Ideal.ne_bot_of_liesOver_of_ne_bot hn P⟩
    exact h.e v (v.p_eq_of_under_eq (Ideal.over_def P _).symm)
  · intro h g hg a
    let v := Seed.post q a
    have hv : v.asIdeal.LiesOver (Ideal.span {(q.val : ℤ)}) :=
      ⟨by rw [v.under_eq, Seed.post_p]⟩
    have he : v.e = 1 := h v.asIdeal hv
    have hc := (Seed.post_spec q).inertia_count a
    rw [show (Seed.post q a).e = 1 from he] at hc
    obtain ⟨b,hb⟩ := Set.ncard_eq_one.mp hc
    have eq (x) (hx : x ∈ inertia q) : loc q x • a = b :=
      Set.mem_singleton_iff.mp (hb ▸ (show loc q x • a ∈
        {c | ∃ u ∈ inertia q, loc q u • a = c} from ⟨x,hx,rfl⟩))
    simpa using (eq g hg).trans (eq 1 (inertia q).one_mem).symm

/-- All conjugates are needed for a general number field. -/
theorem unram_iff_fix_conj (K : IntermediateField ℚ QB) [NumberField K]
    (q : Nat.Primes) : Unram K q ↔ ∀ g ∈ inertia q, ∀ h : GQ, h⁻¹ * loc q g * h ∈ K.fixingSubgroup := by
  let a : Seed.Emb K := K.val.toRingHom
  have hd : a.den = K.fixingSubgroup := by
    ext g
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx => DFunLike.congr_fun h ⟨x,hx⟩,
      fun h => Seed.Emb.ext (fun x => h x.val x.property)⟩
  rw [← glass_iff_unram, Seed.Emb.glass_iff a, hd]

/-- The chosen local inertia group suffices for a Galois field. -/
theorem unram_iff_fix (K : IntermediateField ℚ QB) [NumberField K] [IsGalois ℚ K]
    (q : Nat.Primes) : Unram K q ↔ ∀ g ∈ inertia q, loc q g ∈ K.fixingSubgroup := by
  rw [unram_iff_fix_conj]
  have hN := (InfiniteGalois.normal_iff_isGalois K).mpr inferInstance
  constructor
  · intro h g hg
    simpa using h g hg 1
  · intro h g hg z
    simpa using hN.conj_mem _ (h g hg) z⁻¹

theorem unram_iff_ker {B : Type*} [Group B] (f : GQ →* B) (hf : IsLocallyConstant f)
    (q : Nat.Primes) [NumberField (cut f)] :
    Unram (cut f) q ↔ ∀ g ∈ inertia q, f (loc q g) = 1 := by
  let _ := (cut_galois f hf).2
  rw [unram_iff_fix,cut_fixing f hf]
  rfl

end General


variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)

/-- Trivial inertia on the actual residual representation. -/
theorem residual_unram (hne : q ≠ p) (hq : Ramification.Good E q)
    {g : GLoc q} (hg : g ∈ inertia q) : residual E p (loc q g) = 1 := by
  apply LinearMap.ext
  intro x
  apply (Tate.data E p).first.injective
  apply Subtype.ext
  have he : p.val • ((Tate.data E p).first x).val = 0 :=
    (AddMonoid.End.natCast_apply _ _).symm.trans
      (AddMonoidHom.mem_ker.mp ((Tate.data E p).first x).property)
  have hu := Ramification.unramified E p q hne hq g hg ((Tate.data E p).first x).val
    (by rw [he]; exact fun σ => map_zero _)
  exact (Tate.residual_action E p (loc q g) x).symm.trans hu

theorem level_unram (n : ℕ) (hne : q ≠ p)
    {g : GLoc q} (hg : g ∈ inertia q) : level p n (loc q g) = 1 := by
  rw [level,MonoidHom.comp_apply,cycl_unram (Ne.symm hne) hg,map_one]

variable {A ι : Type*} [CommGroup A] (χ : GQ →* A) (z : ι → Cycle E p)

/-- Exact local condition on the entire recording quotient. -/
theorem recording_trivial (s : GQ) :
    π E p χ z s = 1 ↔ residual E p s = 1 ∧ χ s = 1 ∧ (∀ i, (z i).val s = 0) := by
  rw [← map_one (π E p χ z), eq_iff, map_one, values_one]
  exact ⟨fun h => ⟨congrArg Units.val (congrArg Prod.fst h.1), congrArg Prod.snd h.1,
    fun i => congrFun h.2 i⟩, fun h => ⟨Prod.ext (Units.ext h.1) h.2.1, funext h.2.2⟩⟩

variable [Fintype ι]

theorem recording_unram (hχ : IsLocallyConstant χ) [NumberField (fieldOf E p χ z)]
    (hne : q ≠ p) (hq : Ramification.Good E q)
    (ha : ∀ g ∈ inertia q, χ (loc q g) = 1)
    (hz : ∀ g ∈ inertia q, ∀ i, (z i).val (loc q g) = 0) :
    Unram (fieldOf E p χ z) q := by
  apply (unram_iff_ker _ (recording_lc E p χ z hχ) q).mpr
  intro g hg
  exact (recording_trivial E p χ z _).mpr
    ⟨residual_unram E p q hne hq hg,ha g hg,hz g hg⟩


/-- The restriction is a coboundary on inertia. -/
def UnramClass (c : Cycle E p) : Prop :=
  ∃ x : Leaf p, ∀ g ∈ inertia q, c.val (loc q g) = residual E p (loc q g) x - x

theorem level_unram_iff (n : ℕ) [NumberField (fieldOf E p (level p n) z)] (hne : q ≠ p)
    (hr : ∀ g ∈ inertia q, residual E p (loc q g) = 1) :
    Unram (fieldOf E p (level p n) z) q ↔ ∀ i, UnramClass E p q (z i) := by
  rw [unram_iff_ker _ (recording_lc E p _ z (level_lc p n)) q]
  constructor
  · intro h i
    refine ⟨0,fun g hg => ?_⟩
    rw [map_zero, sub_zero]
    exact ((recording_trivial E p _ z _).mp (h g hg)).2.2 i
  · intro h g hg
    apply (recording_trivial E p _ z _).mpr
    refine ⟨hr g hg,level_unram p q n hne hg,fun i => ?_⟩
    obtain ⟨x,hx⟩ := h i
    rw [hx g hg, hr g hg, Module.End.one_apply, sub_self]

/-- A fixed finite exceptional set independent of the cocycles and levels.
One can also impose an explicit set from good reduction via `residual_unram`. -/
theorem fixed_support :
    ∃ S : Finset Nat.Primes, p ∈ S ∧
      ∀ q ∉ S, ∀ g ∈ inertia q, residual E p (loc q g) = 1 := by
  let f := (residual E p).asGroupHom
  let _ := (cut_galois _ (residual_lc E p)).1
  obtain ⟨S,hS⟩ := Marked.away (cut f)
  refine ⟨insert p S, Finset.mem_insert_self _ _, fun q hq g hg => ?_⟩
  have h := hS q (fun h => hq (Finset.mem_insert_of_mem h)) g hg
  rw [cut_fixing f (residual_lc E p)] at h
  exact congrArg Units.val (MonoidHom.mem_ker.mp h)

variable (n : ℕ)

def levelD (m : ℕ) :=
  p.val ^ n * (p.val - 1) * (Nat.card (Delta E p) * p.val ^ (2 * m))

theorem level_absolute_le :
    finrank ℚ (fieldOf E p (level p n) z) ≤ levelD E p n (Fintype.card ι) := by
  rw [← over_mul (abelian_le E p (level p n) z (level_lc p n)),level_degree]
  exact Nat.mul_le_mul_left _ (level_bound E p n z)

/-- Uniform estimate on every subfield, matching the two support
conditions used in the exceptional-field count. -/
theorem level_support (S : Finset Nat.Primes) (hp : p ∈ S)
    (hr : ∀ q ∉ S, ∀ g ∈ inertia q, residual E p (loc q g) = 1)
    (P : ℕ) (hz : ∀ q ∉ S, ¬ q.val ∣ P → ∀ i, UnramClass E p q (z i))
    (K : IntermediateField ℚ QB) [NumberField K] (hk : K ≤ fieldOf E p (level p n) z) :
    let D := levelD E p n (Fintype.card ι)
    Discriminant.radical S K ∣ P ∧
      (discr K).natAbs ≤ (D.factorial * ∏ r ∈ S, r.val) ^ D * (Discriminant.radical S K) ^ D := by
  let _ := (galois E p _ z (level_lc p n)).1
  let _ := NumberField.of_module_finite ℚ (fieldOf E p (level p n) z)
  apply Discriminant.subfield S K _ (inclusion hk) (level_absolute_le E p z n)
  intro q hq hd
  exact (level_unram_iff E p q z n (fun he => hq (he.symm ▸ hp)) (hr q hq)).mpr (hz q hq hd)

end ECPoints.Curve.Record

#print axioms ECPoints.Curve.Record.glass_iff_unram
#print axioms ECPoints.Curve.Record.unram_iff_ker
#print axioms ECPoints.Curve.Record.residual_unram
#print axioms ECPoints.Curve.Record.recording_unram
#print axioms ECPoints.Curve.Record.level_unram_iff
#print axioms ECPoints.Curve.Record.fixed_support
#print axioms ECPoints.Curve.Record.level_support
