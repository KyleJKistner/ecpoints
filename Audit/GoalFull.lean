import MRField
import MRField.Cost
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
import OAI.NumberTheory.Transcendence.Arith.CFT.Lower
import OAI.NumberTheory.Transcendence.Arith.CFT.NormCharacter
import OAI.NumberTheory.Transcendence.Arith.Prime.Chebotarev

/-! A separate client of the final theorem, with the indexing family and
the map on rational points written directly in the statement. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace CheckQuestionA
open Filter Module IntermediateField
open scoped Classical Topology

variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k) {p m : ℕ}

def family (k : Type) [Field k] [NumberField k] (p m : ℕ) (X : ℝ) :
    Set (IntermediateField k (AlgebraicClosure k)) :=
  {L | (FiniteDimensional k L ∧ IsGalois k L ∧ IsCyclic Gal(L/k) ∧ finrank k L = p^m) ∧
      ((MRField.condIdeal L).absNorm : ℝ) ≤ X}

theorem point_stability (hp : p.Prime) (odd : 2 < p) (hm : 0 < m) :
    Tendsto (fun X : ℝ =>
      (({L ∈ family k p m X |
        Function.Bijective (A.map (IsScalarTower.toAlgHom k k L))}.ncard : ℝ) /
        ((family k p m X).ncard : ℝ))) atTop (𝓝 1) := by
  simpa only [family,Set.mem_ofPred_eq,MRField.Cyclic,MRField.conductor,and_assoc]
    using MRField.mazurRubinQuestionA A hp odd hm

include A in
theorem denominator (hp : p.Prime) (odd : 2 < p) (hm : 0 < m) :
    ∀ᶠ X : ℝ in atTop, (family k p m X).Finite ∧ 0 < (family k p m X).ncard :=
  MRField.conductor_count A hp odd hm

end CheckQuestionA
#check @MRField.mazurRubinQuestionA
#check @CheckQuestionA.point_stability
#print axioms CheckQuestionA.point_stability
#print axioms CheckQuestionA.denominator

namespace CheckQuestionA
open Filter Module IntermediateField
open scoped Classical Topology

variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k) {p m : ℕ}

/-- Finiteness for each real bound, without any assumption on an abelian variety. -/
theorem finite_family (k : Type) [Field k] [NumberField k] (hp : p.Prime) (m : ℕ) (X : ℝ) :
    (family k p m X).Finite := by
  have h := MRField.fields_finite k ⌊max X 0⌋₊ (pow_ne_zero m hp.ne_zero)
  rw [← MRField.RealCutoff.ball_eq _ (le_max_right X 0)] at h
  exact h.subset fun _ hL => ⟨hL.1, le_trans hL.2 (le_max_left X 0)⟩

/-- The number of extensions tends to infinity, including at the prime two. -/
theorem count_diverges (k : Type) [Field k] [NumberField k] (hp : p.Prime) (hm : 0 < m) :
    Tendsto (fun X : ℝ => (family k p m X).ncard) atTop atTop := by
  have hd := MRField.denominator hp hm k
  refine (hd.comp (tendsto_nat_floor_atTop (α := ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hx
  rw [Function.comp_apply, ← MRField.RealCutoff.ball_eq _ hx]
  rfl

/-- Density one in this family entails an unbounded count of fields
over which the full group of rational points stays the same. -/
theorem many (hp : p.Prime) (hm : 0 < m)
    (h : Tendsto (fun X : ℝ =>
      (({L ∈ family k p m X |
        Function.Bijective (A.map (IsScalarTower.toAlgHom k k L))}.ncard : ℝ) /
        ((family k p m X).ncard : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun X : ℝ => {L ∈ family k p m X |
      Function.Bijective (A.map (IsScalarTower.toAlgHom k k L))}.ncard) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have half := h.eventually (Ioi_mem_nhds (show (1:ℝ) / 2 < 1 by norm_num))
  filter_upwards [half, (count_diverges k hp hm).eventually (eventually_ge_atTop (2*b+1))]
    with X good large
  let N := (family k p m X).ncard
  let M := {L ∈ family k p m X |
    Function.Bijective (A.map (IsScalarTower.toAlgHom k k L))}.ncard
  change 1 / (2:ℝ) < (M : ℝ) / N at good
  change 2*b+1 ≤ N at large
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hM := (lt_div_iff₀ hn).mp good
  have big : 2 * (b:ℝ) + 1 ≤ N := by exact_mod_cast large
  have out : (b:ℝ) ≤ M := by linarith
  exact Nat.cast_le.mp out

end CheckQuestionA
#print axioms CheckQuestionA.finite_family
#print axioms CheckQuestionA.count_diverges
#print axioms CheckQuestionA.many

namespace CheckQuestionA
open Filter Module IntermediateField
open scoped Classical Topology
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k) {p m : ℕ}

theorem stable_count (hp : p.Prime) (odd : 2 < p) (hm : 0 < m) :
    Tendsto (fun X : ℝ => {L ∈ family k p m X |
      Function.Bijective (A.map (IsScalarTower.toAlgHom k k L))}.ncard) atTop atTop :=
  many A hp hm (point_stability A hp odd hm)

end CheckQuestionA
#print axioms CheckQuestionA.stable_count


/-!
# The full finite conductor of a cyclic extension

The conductor ideal computed from a faithful character is the least
common multiple, under divisibility, of the conductors of all characters
factoring through the extension. This includes conductors at wild places.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace MRField.Whole
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {L : Ext k} {d : ℕ}

/-- Every character factoring through the extension is dominated at each
finite place by the same faithful character. -/
theorem divides (χ ψ : Character k) (le : ψ.cut ≤ χ.cut) :
    Cond.ideal (Arch.idele k ψ) ∣ Cond.ideal (Arch.idele k χ) := by
  let S := Cond.ram (Arch.idele k ψ)
  let T := Cond.ram (Arch.idele k χ)
  have sub : S ⊆ T := by
    intro v hv
    exact (Cond.positive _ v).mp (((Cond.positive _ v).mpr hv).trans_le (χ.depth_le ψ le v))
  unfold Cond.ideal
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset S T
    (fun v => v.asIdeal ^ Cond.depth (Arch.idele k χ) v) sub)
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun v _ => pow_dvd_pow _ (χ.depth_le ψ le v))

theorem least_common_multiple (cyc : Cyclic d L) (I : Ideal (𝓞 (Arch.number k))) :
    condIdeal L ∣ I ↔
      ∀ ψ : Character k, ψ.cut ≤ L → Cond.ideal (Arch.idele k ψ) ∣ I := by
  obtain ⟨χ,rfl,_⟩ := Character.exists_primitive L cyc
  rw [χ.marked]
  exact ⟨fun h ψ hψ => dvd_trans (divides χ ψ hψ) h, fun h => h χ le_rfl⟩

/-- An equivalent real cutoff with no choice of a generator. -/
theorem cutoff (cyc : Cyclic d L) (X : ℝ) :
    (conductor L : ℝ) ≤ X ↔
      ∀ ψ : Character k, ψ.cut ≤ L → (Cond.size (Arch.idele k ψ) : ℝ) ≤ X := by
  obtain ⟨χ,rfl,_⟩ := Character.exists_primitive L cyc
  rw [χ.marked_cost]
  refine ⟨fun bound ψ hψ => ?_, fun h => h χ le_rfl⟩
  obtain ⟨i,rfl⟩ := (χ.power ψ).mp hψ
  exact (Nat.cast_le.mpr (χ.cost_pow i)).trans bound

theorem positive (cyc : Cyclic d L) : 0 < conductor L := by
  obtain ⟨χ,rfl,_⟩ := Character.exists_primitive L cyc
  rw [χ.marked_cost]
  exact χ.cost_pos

end MRField.Whole
#print axioms MRField.Whole.divides
#print axioms MRField.Whole.least_common_multiple
#print axioms MRField.Whole.cutoff
#print axioms MRField.Whole.positive

namespace CheckQuestionA
open Filter Module IntermediateField
open scoped Classical Topology
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k) {p m : ℕ}

/-- A second description uses every finite character of the extension. -/
def allCharacters (k : Type) [Field k] [NumberField k] (p m : ℕ) (X : ℝ) :
    Set (IntermediateField k (AlgebraicClosure k)) :=
  {L | (FiniteDimensional k L ∧ IsGalois k L ∧ IsCyclic Gal(L/k) ∧ finrank k L = p^m) ∧
      ∀ ψ : MRField.Character k, ψ.cut ≤ L →
        (MRField.Cond.size (MRField.Arch.idele k ψ) : ℝ) ≤ X}

theorem allCharacters_eq (k : Type) [Field k] [NumberField k] (p m : ℕ) (X : ℝ) :
    allCharacters k p m X = family k p m X := by
  ext L
  exact and_congr_right fun h => (MRField.Whole.cutoff (L := L) (d := p^m) h X).symm

theorem full_conductor (hp : p.Prime) (odd : 2 < p) (hm : 0 < m) :
    Tendsto (fun X : ℝ =>
      (({L ∈ allCharacters k p m X |
        Function.Bijective (A.map (IsScalarTower.toAlgHom k k L))}.ncard : ℝ) /
        ((allCharacters k p m X).ncard : ℝ))) atTop (𝓝 1) := by
  simp only [allCharacters_eq]
  exact point_stability A hp odd hm

end CheckQuestionA
#print axioms CheckQuestionA.allCharacters_eq
#print axioms CheckQuestionA.full_conductor

namespace CheckQuestionA
open AlgebraicGeometry CategoryTheory Filter Module IntermediateField
open scoped Classical Topology MonObj

/-- State the conclusion with points as scheme morphisms over the base.
The arrow is precomposition by Spec of the field inclusion. -/
theorem scheme_points {k : Type} [Field k] [NumberField k]
    (V : Over (Spec (.of k))) [IsProper V.hom] [GeometricallyIntegral V.hom] [GrpObj V]
    {p m : ℕ} (hp : p.Prime) (odd : 2 < p) (hm : 0 < m) :
    Tendsto (fun X : ℝ =>
      (({L ∈ allCharacters k p m X | Function.Bijective
        (fun P : SAV.spec k k ⟶ V => SAV.specMap (IsScalarTower.toAlgHom k k L) ≫ P)}.ncard : ℝ) /
        ((allCharacters k p m X).ncard : ℝ))) atTop (𝓝 1) := by
  let A : SAV.AbVar k := { sch := V }
  exact full_conductor A hp odd hm

end CheckQuestionA
#check @CheckQuestionA.scheme_points
#print axioms CheckQuestionA.scheme_points

/-! How subfields of an algebraic closure count extensions up to isomorphism. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace CheckQuestionA
open MRField IntermediateField Module
open scoped Classical
variable {k : Type} [Field k]

/-- Two normal extensions inside the chosen closure cannot be different
representatives of the same isomorphism class over the base. -/
theorem same_field {L M : Ext k} [Normal k L] (e : L ≃ₐ[k] M) : L = M := by
  have eq := (M.val.comp e.toAlgHom).fieldRange_of_normal
  rw [← AlgHom.map_fieldRange, AlgEquiv.fieldRange_eq_top e,
    ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val] at eq
  exact eq.symm

/-- Every abstract finite cyclic extension occurs exactly once. -/
theorem class_representative (E : Type) [Field E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E] [IsCyclic Gal(E/k)] :
    ∃! L : Ext k, Cyclic (finrank k E) L ∧ Nonempty (E ≃ₐ[k] L) := by
  let i : E →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let e := i.equivFieldRange
  let : IsGalois k i.fieldRange := IsGalois.of_algEquiv e
  refine ⟨i.fieldRange, ⟨⟨?_, inferInstance, ?_, ?_⟩, ⟨e⟩⟩, ?_⟩
  · exact FiniteDimensional.of_injective e.symm.toLinearEquiv.toLinearMap e.symm.injective
  · exact isCyclic_of_surjective e.autCongr.toMonoidHom e.autCongr.surjective
  · exact e.toLinearEquiv.finrank_eq.symm
  · rintro M ⟨_, ⟨f⟩⟩
    exact (same_field (e.symm.trans f)).symm

variable (A : SAV.AbVar k)
    {D E : Type} [Field D] [Field E] [Algebra k D] [Algebra k E]

/-- Point stability passes to every subextension, using any embedding. -/
theorem points_descend (i : D →ₐ[k] E)
    (h : Function.Bijective (A.map (IsScalarTower.toAlgHom k k E))) :
    Function.Bijective (A.map (IsScalarTower.toAlgHom k k D)) := by
  refine ⟨A.map_injective _, fun P => ?_⟩
  obtain ⟨Q, hQ⟩ := h.2 (A.map i P)
  refine ⟨Q, A.map_injective i ?_⟩
  have eq : i.comp (IsScalarTower.toAlgHom k k D) = IsScalarTower.toAlgHom k k E :=
    AlgHom.ext fun x => i.commutes x
  rw [← A.map_comp, eq]
  exact hQ

/-- The predicate counted in the numerator is invariant under changing
the representative of an extension. -/
theorem points_invariant (e : D ≃ₐ[k] E) :
    Function.Bijective (A.map (IsScalarTower.toAlgHom k k D)) ↔
    Function.Bijective (A.map (IsScalarTower.toAlgHom k k E)) :=
  ⟨points_descend A e.symm.toAlgHom, points_descend A e.toAlgHom⟩

end CheckQuestionA
#print axioms CheckQuestionA.same_field
#print axioms CheckQuestionA.class_representative
#print axioms CheckQuestionA.points_descend
#print axioms CheckQuestionA.points_invariant

/-! A uniform bound on the effect of doubling a conductor cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace CheckQuestionA
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter MRField MRField.Primes MRField.Ray
open scoped Classical Topology

theorem total_doubling (K : Type) [Field K] [NumberField K] {d : ℕ} (hd : 1 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, total K d (2*x) ≤ C * total K d x := by
  have h : d ≠ 0 := (zero_lt_one.trans hd).ne'
  let : NeZero d := ⟨h⟩
  obtain ⟨S,hs⟩ := Ray.regular K h
  obtain ⟨B,hB,hl⟩ := lower_count hs h
  let T := 2 * (B:ℝ)
  have ht : 1 ≤ T := by
    have hb : (1:ℝ) ≤ B := Nat.one_le_cast.mpr hB
    unfold T
    linarith
  obtain ⟨C,hC,hU⟩ := sample_comparison hd hs ht
  have big : Tendsto (fun x : ℕ => (x:ℝ)/B) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [big.eventually hU] with x hX
  have e : T*((x:ℝ)/B) = ((2*x : ℕ):ℝ) := by
    unfold T
    push_cast
    field_simp
  rw [e,samples_card] at hX
  have out' := Primes.out S (((2*x : ℕ)):ℝ)
  exact (upper_count hs h out' (2*x) (Primes.full S (Nat.cast_nonneg _))).trans
    (hX.trans (mul_le_mul_of_nonneg_left (hl x _ out') hC.le))

theorem field_doubling (k : Type) [Field k] [NumberField k] {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ((fields k (p^m) (2*x)).ncard : ℝ) ≤ C * (fields k (p^m) x).ncard := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let : Fact p.Prime := ⟨hp⟩
  have hd : 1 < p^(a+1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero a)
  have hn := (zero_lt_one.trans hd).ne'
  obtain ⟨C,hC,h⟩ := total_doubling (Arch.number k) hd
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,Sampling.at_most_twice k p a] with x hx h2
  have h3 : ((marks k (p^(a+1)) (2*x)).ncard : ℝ) ≤ total (Arch.number k) (p^(a+1)) (2*x) := by
    rw [all_count]
    exact Nat.cast_le.mpr (Set.ncard_le_ncard (marks_sub k _) (all_finite k _ hn))
  have ht : (0:ℝ) < Nat.totient (p^(a+1)) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (zero_lt_one.trans hd))
  have h4 := h3.trans (hx.trans (mul_le_mul_of_nonneg_left h2 hC.le))
  rw [marks_count k _ hn,marks_count k _ hn,Nat.cast_mul,Nat.cast_mul] at h4
  apply le_of_mul_le_mul_right _ ht
  exact h4.trans_eq (by ring)

end CheckQuestionA
#print axioms CheckQuestionA.total_doubling
#print axioms CheckQuestionA.field_doubling

/-! Arbitrary tie breaking in an enumeration by increasing conductor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace CheckQuestionA
open Filter MRField
open scoped Classical Topology

private theorem subset_frequency {α : Type} {S T : Set α} (sub : S ⊆ T)
    (ht : T.Finite) (hs : 0 < S.ncard) {C : ℝ} (bound : (T.ncard : ℝ) ≤ C * S.ncard)
    (P : α → Prop) : fraction S P ≤ C * fraction T P := by
  have ps : (0:ℝ) < S.ncard := Nat.cast_pos.mpr hs
  have pt : (0:ℝ) < T.ncard := Nat.cast_pos.mpr (hs.trans_le (Set.ncard_le_ncard sub ht))
  have le : ({a ∈ S | P a}.ncard : ℝ) ≤ {a ∈ T | P a}.ncard :=
    Nat.cast_le.mpr (Set.ncard_le_ncard (fun a h => ⟨sub h.1,h.2⟩) (ht.sep P))
  unfold fraction
  rw [← mul_div_assoc,div_le_div_iff₀ ps pt]
  exact (mul_le_mul_of_nonneg_right le pt.le).trans
    ((mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)).trans_eq (by ring))

variable {k : Type} [Field k] [NumberField k] {p m : ℕ}

/-- For a prefix ending within a tie, the next conductor bounds it from above.
All strictly smaller conductors have already occurred. -/
theorem ordered_of_limit (hp : p.Prime) (hm : 0 < m) (P : Ext k → Prop)
    (stable : Tendsto (fun x => fraction (fields k (p^m) x) P) atTop (𝓝 1))
    (E : ℕ → Ext k) (inj : Function.Injective E)
    (all : Set.range E = {L | Cyclic (p^m) L})
    (order : Monotone fun n => conductor (E n)) :
    Tendsto (fun N : ℕ =>
      (({i ∈ (Finset.range N : Set ℕ) | P (E i)}.ncard : ℝ) / N)) atTop (𝓝 1) := by
  have hd := pow_ne_zero m hp.ne_zero
  have valid (i : ℕ) : Cyclic (p^m) (E i) := by
    have h : E i ∈ Set.range E := Set.mem_range_self i
    rwa [all] at h
  let T := fun N => E '' (Finset.range N : Set ℕ)
  have finite (N) : (T N).Finite := (Finset.finite_toSet _).image _
  have size (N) : (T N).ncard = N := by
    rw [show T N = _ from rfl,Set.ncard_image_of_injective _ inj,
      Set.ncard_coe_finset,Finset.card_range]
  have small (N) : T N ⊆ fields k (p^m) (conductor (E N)) := by
    rintro L ⟨i,hi,rfl⟩
    exact ⟨valid i, order (Nat.le_of_lt (Finset.mem_range.mp hi))⟩
  let x := fun N => conductor (E N) - 1
  have hbig : Tendsto x atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_gt_atTop (fields k (p^m) b).ncard] with N hN
    change b ≤ conductor (E N) - 1
    by_contra! e
    have le : conductor (E N) ≤ b := by omega
    have inc : T N ⊆ fields k (p^m) b :=
      fun _ h => ⟨(small N h).1,(small N h).2.trans le⟩
    exact hN.not_ge (size N ▸ Set.ncard_le_ncard inc (fields_finite k b hd))
  have lower (N) (hx : 1 ≤ x N) : fields k (p^m) (x N) ⊆ T N := by
    intro L hL
    have inrange : L ∈ Set.range E := by rw [all]; exact hL.1
    obtain ⟨i,rfl⟩ := inrange
    refine ⟨i,Finset.mem_range.mpr ?_,rfl⟩
    by_contra! h
    have h₁ : conductor (E N) ≤ conductor (E i) := order h
    have h₂ : conductor (E i) ≤ x N := hL.2
    unfold x at hx h₂
    omega
  let u := fun N => 2 * x N
  have hu : Tendsto u atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hbig.eventually (eventually_ge_atTop b)] with N h
    change b ≤ 2 * x N
    omega
  have upper (N) (hx : 1 ≤ x N) : T N ⊆ fields k (p^m) (u N) := by
    have le : conductor (E N) ≤ u N := by unfold u x; unfold x at hx; omega
    exact fun _ h => ⟨(small N h).1,(small N h).2.trans le⟩
  let bad := fun L => ¬ P L
  have rare : Tendsto (fun N => fraction (fields k (p^m) (u N)) bad) atTop (𝓝 0) := by
    have h := (stable.comp hu).const_sub 1
    rw [sub_self] at h
    refine h.congr' ?_
    have cnt := (MRField.denominator hp hm k).comp hu
    filter_upwards [cnt.eventually (eventually_gt_atTop 0)] with N hN
    have hf := fields_finite k (u N) hd
    exact (fraction.compl hf ((Set.ncard_pos hf).mp hN) P).symm
  obtain ⟨C,hC,double⟩ := field_doubling k hp hm
  have limit : Tendsto (fun N => fraction (T N) bad) atTop (𝓝 0) := by
    have h := rare.const_mul C
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun N => fraction.nonneg _ _) ?_ h
    filter_upwards [eventually_gt_atTop 0,hbig.eventually (eventually_ge_atTop 1),
      hbig.eventually double] with N hN hx h2
    apply subset_frequency (upper N hx) (fields_finite k _ hd) (by rwa [size])
    exact h2.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Set.ncard_le_ncard (lower N hx) (finite N))) hC.le)
  have h := limit.const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have pos := (Set.ncard_pos (finite N)).mp (by rwa [size])
  have eq : {L ∈ T N | P L} = E '' {i ∈ (Finset.range N : Set ℕ) | P (E i)} := by
    ext L
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,h⟩
      exact ⟨i,⟨hi,h⟩,rfl⟩
    · rintro ⟨i,⟨hi,h⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,h⟩
  change 1 - fraction (T N) (fun L => ¬ P L) = _
  rw [fraction.compl (finite N) pos P,sub_sub_cancel,fraction,eq,Set.ncard_image_of_injective _ inj,size]

theorem ordered_points_of_answer (A : SAV.AbVar k) (hp : p.Prime) (hm : 0 < m)
    (h : QuestionA A p m) (E : ℕ → Ext k) (inj : Function.Injective E)
    (all : Set.range E = {L | Cyclic (p^m) L})
    (order : Monotone fun n => conductor (E n)) :
    Tendsto (fun N : ℕ =>
      (({i ∈ (Finset.range N : Set ℕ) | Function.Bijective
        (A.map (IsScalarTower.toAlgHom k k (E i)))}.ncard : ℝ) / N)) atTop (𝓝 1) :=
  ordered_of_limit hp hm (RealCutoff.unchanged A) (by rw [RealCutoff.unchanged_eq]; exact h)
    E inj all order

end CheckQuestionA
#print axioms CheckQuestionA.ordered_of_limit
#print axioms CheckQuestionA.ordered_points_of_answer

/-! Existence of an enumeration of all the cyclic fields in conductor order. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace CheckQuestionA
open Filter MRField
open scoped Classical

theorem exists_ordered (k : Type) [Field k] [NumberField k] {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) :
    ∃ E : ℕ → Ext k, Function.Injective E ∧ Set.range E = {L | Cyclic (p^m) L} ∧
      Monotone fun n => conductor (E n) := by
  let d := p^m
  have hd : d ≠ 0 := pow_ne_zero _ hp.ne_zero
  have avail (s : Finset (Ext k)) : ∃ r : ℕ, ∃ L : Ext k, Cyclic d L ∧ L ∉ s ∧ conductor L = r := by
    obtain ⟨x,hx⟩ := ((MRField.denominator hp hm k).eventually (eventually_gt_atTop s.card)).exists
    by_contra hn
    have sub : fields k d x ⊆ (s : Set (Ext k)) := by
      intro L hL
      by_contra no
      exact hn ⟨conductor L,L,hL.1,no,rfl⟩
    have le := Set.ncard_le_ncard sub s.finite_toSet
    rw [Set.ncard_coe_finset] at le
    exact hx.not_ge le
  have pick (s : Finset (Ext k)) :
      ∃ L : Ext k, Cyclic d L ∧ L ∉ s ∧ ∀ M : Ext k, Cyclic d M → M ∉ s →
        conductor L ≤ conductor M := by
    obtain ⟨L,hL,no,c⟩ := Nat.find_spec (avail s)
    refine ⟨L,hL,no,fun M hM nM => ?_⟩
    rw [c]
    exact Nat.find_min' (avail s) ⟨M,hM,nM,rfl⟩
  choose next ok using pick
  let s : ℕ → Finset (Ext k) := Nat.rec ∅ fun _ T => insert (next T) T
  let E := fun n => next (s n)
  have step (n) : s (n+1) = insert (E n) (s n) := rfl
  have chain : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    rw [step]
    exact fun _ h => Finset.mem_insert_of_mem h
  have before {i j : ℕ} (lt : i < j) : E i ∈ s j := by
    apply chain (show i+1 ≤ j from lt)
    rw [step]
    exact Finset.mem_insert_self _ _
  have later {i j : ℕ} (le : i ≤ j) : E j ∉ s i := fun h => (ok (s j)).2.1 (chain le h)
  have distinct {i j} (h : i < j) : E i ≠ E j := by
    intro eq
    have mem := before h
    rw [eq] at mem
    exact later le_rfl mem
  have inj : Function.Injective E := by
    intro i j eq
    exact le_antisymm (le_of_not_gt fun h => distinct h eq.symm) (le_of_not_gt fun h => distinct h eq)
  refine ⟨E,inj,?_,fun i j le => (ok (s i)).2.2 _ (ok (s j)).1 (later le)⟩
  ext L
  constructor
  · rintro ⟨n,rfl⟩
    exact (ok (s n)).1
  intro hL
  by_contra miss
  have absent (n) : L ∉ s n := by
    induction n with
    | zero => exact Finset.notMem_empty _
    | succ n ih =>
      rw [step,Finset.mem_insert]
      exact fun hit => hit.elim (fun he => miss ⟨n,he.symm⟩) ih
  let T := fields k d (conductor L)
  have sub : E '' (Finset.range (T.ncard+1) : Set ℕ) ⊆ T := by
    rintro M ⟨i,_,rfl⟩
    exact ⟨(ok (s i)).1,(ok (s i)).2.2 _ hL (absent i)⟩
  have le := Set.ncard_le_ncard sub (fields_finite k _ hd)
  rw [Set.ncard_image_of_injective _ inj,Set.ncard_coe_finset,Finset.card_range] at le
  exact Nat.not_succ_le_self _ le

end CheckQuestionA
#print axioms CheckQuestionA.exists_ordered

/-! An explicit limit for the first N fields, even within conductor ties. -/
noncomputable section
set_option autoImplicit false
namespace CheckQuestionA
open Filter MRField
open scoped Classical Topology

theorem ordered_points {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)
    {p m : ℕ} (hp : p.Prime) (odd : 2 < p) (hm : 0 < m)
    (E : ℕ → Ext k) (inj : Function.Injective E)
    (all : Set.range E = {L | Cyclic (p^m) L})
    (order : Monotone fun n => conductor (E n)) :
    Tendsto (fun N : ℕ =>
      (({i ∈ (Finset.range N : Set ℕ) | Function.Bijective
        (A.map (IsScalarTower.toAlgHom k k (E i)))}.ncard : ℝ) / N)) atTop (𝓝 1) :=
  ordered_points_of_answer A hp hm (MRField.answer A hp odd hm) E inj all order

end CheckQuestionA
#check @CheckQuestionA.ordered_points
#print axioms CheckQuestionA.ordered_points

/-! Transport the conductor ideal to the original number field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace CheckQuestionA
open NumberField MRField
open scoped Classical
variable {k : Type} [Field k] [NumberField k]

def back (k : Type) [Field k] [NumberField k] : 𝓞 (Arch.number k) ≃+* 𝓞 k :=
  RingOfIntegers.mapRingEquiv (RingEquiv.ofBijective (MRGeometry.Base.chosen k)
    ⟨(MRGeometry.Base.chosen k).injective, MRGeometry.Base.chosen_onto k⟩).symm

def ground_conductor (L : Ext k) : Ideal (𝓞 k) :=
  (condIdeal L).map ((back k) : 𝓞 (Arch.number k) →+* 𝓞 k)

theorem ground_norm (L : Ext k) : (ground_conductor L).absNorm = MRField.conductor L :=
  (Nat.card_congr (Ideal.quotientEquiv (condIdeal L) (ground_conductor L) (back k) rfl).toEquiv).symm

theorem ground_lcm {d : ℕ} {L : Ext k} (cyc : Cyclic d L) (I : Ideal (𝓞 k)) :
    ground_conductor L ∣ I ↔
      ∀ ψ : Character k, ψ.cut ≤ L →
        (Cond.ideal (Arch.idele k ψ)).map ((back k) : 𝓞 (Arch.number k) →+* 𝓞 k) ∣ I := by
  obtain ⟨χ,rfl,_⟩ := Character.exists_primitive L cyc
  rw [ground_conductor,χ.marked]
  refine ⟨fun h ψ hψ => dvd_trans ?_ h, fun h => h χ le_rfl⟩
  obtain ⟨J,hJ⟩ := Whole.divides χ ψ hψ
  exact ⟨J.map ((back k) : 𝓞 (Arch.number k) →+* 𝓞 k), by rw [hJ,Ideal.map_mul]⟩

open Module IntermediateField
def overBase (k : Type) [Field k] [NumberField k] (p m : ℕ) (X : ℝ) :
    Set (IntermediateField k (AlgebraicClosure k)) :=
  {L | (FiniteDimensional k L ∧ IsGalois k L ∧ IsCyclic Gal(L/k) ∧ finrank k L = p^m) ∧
      ((ground_conductor L).absNorm : ℝ) ≤ X}

theorem overBase_eq (p m : ℕ) (X : ℝ) : overBase k p m X = family k p m X := by
  ext L
  exact and_congr_right fun _ => by rw [ground_norm,MRField.conductor]

open AlgebraicGeometry CategoryTheory Filter
open scoped Topology MonObj
theorem over_base_points {k : Type} [Field k] [NumberField k]
    (V : Over (Spec (.of k))) [IsProper V.hom] [GeometricallyIntegral V.hom] [GrpObj V]
    {p m : ℕ} (hp : p.Prime) (odd : 2 < p) (hm : 0 < m) :
    Tendsto (fun X : ℝ =>
      (({L ∈ overBase k p m X | Function.Bijective
        (fun P : SAV.spec k k ⟶ V => SAV.specMap (IsScalarTower.toAlgHom k k L) ≫ P)}.ncard : ℝ) /
        ((overBase k p m X).ncard : ℝ))) atTop (𝓝 1) := by
  simp only [overBase_eq]
  let A : SAV.AbVar k := { sch := V }
  exact point_stability A hp odd hm

end CheckQuestionA
#check @CheckQuestionA.over_base_points
#print axioms CheckQuestionA.ground_norm
#print axioms CheckQuestionA.ground_lcm
#print axioms CheckQuestionA.overBase_eq
#print axioms CheckQuestionA.over_base_points

/-! The norm definition of the conductor.  Work with the actual extension
inside the chosen complex closure and the subgroup of principal ideles
times norms. No character is needed to specify the local tests. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500
namespace MRField.NormTest
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField
open scoped Classical

variable {k : Type} [Field k] [NumberField k] (L : Ext k)
local notation "K₀" => Arch.number k

def embedded : IntermediateField ℚ ℂ :=
  ((L.restrictScalars ℚ).map (Arch.iso k).toAlgHom).map qbar.val

theorem contains_base : K₀ ≤ embedded L := by
  rintro _ ⟨u,⟨a,rfl⟩,rfl⟩
  exact ⟨_,⟨algebraMap k (AlgebraicClosure k) a,L.algebraMap_mem a,rfl⟩,rfl⟩

instance embeddedNumber [FiniteDimensional k L] : NumberField (embedded L) := by
  let : NumberField (L.restrictScalars ℚ) := NumberField.of_module_finite k L
  exact numberField_map _ _

theorem fixing : GKrel K₀ (embedded L) =
    L.fixingSubgroup.comap (Arch.group k).symm.toMonoidHom := by
  ext g
  rw [mem_GKrel,embedded,GK_map,Subgroup.mem_comap,
    IntermediateField.mem_fixingSubgroup_iff,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    apply (Arch.iso k).injective
    change Arch.iso k ((Arch.iso k).symm (g.val (Arch.iso k x))) = _
    rw [AlgEquiv.apply_symm_apply]
    exact h _ ⟨x,hx,rfl⟩
  · rintro h _ ⟨x,hx,rfl⟩
    have e := congrArg (Arch.iso k) (h x hx)
    change Arch.iso k ((Arch.iso k).symm (g.val (Arch.iso k x))) = _ at e
    rw [AlgEquiv.apply_symm_apply] at e
    exact e

variable (χ : Character k)

theorem field_eq : embedded χ.cut = (Arch.marks k χ).H := by
  let := χ.galois.1
  have e : GKrel K₀ (embedded χ.cut) = (Arch.marks k χ).ker := by
    rw [fixing,χ.fixing]
    rfl
  exact le_antisymm ((GKrel_le_iff (Arch.marks k χ).le_H).mp
    (by rw [e,Char.GKrel_H])) (((Arch.marks k χ).H_le_iff (contains_base χ.cut)).mpr e.le)

def subgroup {K E : IntermediateField ℚ ℂ} [NumberField K] [NumberField E] (i : K ≤ E) :
    Subgroup (Idele K) :=
  Idele.diag.range ⊔ (Idele.normMap (inc i)).range

/-- Equality follows from the two norm index bounds and reciprocity. -/
theorem norm_kernel {K : IntermediateField ℚ ℂ} [NumberField K]
    (a : GalChar K) (ψ : Hecke K) (hm : Match a ψ) :
    subgroup a.le_H = ψ.ker := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have lo := NormBound.assemblyStep K a.H
  have inc₁ : subgroup a.le_H ≤ ψ.ker :=
    sup_le ψ.le_ker_diag (hm.trivial_norm a.le_H a.GKrel_H.le)
  have : (subgroup a.le_H).FiniteIndex := Idele.finiteIndex
    (Subgroup.isOpen_mono le_sup_right lo.isOpen) le_sup_left
  have ub : (subgroup a.le_H).index ≤ ψ.ker.index := by
    rw [← ψ.orderOf_eq,← hm.order_eq NormBound.assemblyStep,← a.finrank_H]
    exact UpperNorm.assemblyStep K a.H lo.isOpen
  exact inc₁.eq_or_lt.resolve_right (fun h => (Subgroup.index_strictAnti h).not_ge ub)

theorem kernel [FiniteDimensional k χ.cut] :
    subgroup (contains_base χ.cut) = (Arch.idele k χ).ker := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  suffices ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (i : K₀ ≤ F),
      F = (Arch.marks k χ).H → subgroup i = (Arch.idele k χ).ker from
    this _ (contains_base χ.cut) (field_eq χ)
  rintro F _ i rfl
  exact norm_kernel _ _ (GalChar.match_hecke (Arch.marks k χ))

variable [FiniteDimensional k L]

/-- Test the local units at level zero and the principal units at higher levels. -/
def accepts (v : FinPlace K₀) (n : ℕ) : Prop :=
  ∀ x ∈ (Place.fin v).subgroup, Cond.close v x n →
    Idele.single (.fin v) x ∈ subgroup (contains_base L)

theorem depth [FiniteDimensional k χ.cut] (v : FinPlace K₀) (n : ℕ) :
    Cond.depth (Arch.idele k χ) v ≤ n ↔ accepts χ.cut v n := by
  rw [Cond.spec,accepts,kernel]
  rfl

theorem infinity {d : ℕ} (cyc : Cyclic d L) (odd : Odd d)
    (v : InfinitePlace K₀) (x : (Place.inf v).Completionˣ) :
    Idele.single (.inf v) x ∈ subgroup (contains_base L) := by
  obtain ⟨a,rfl,ha⟩ := Character.exists_primitive L cyc
  rw [kernel,Hecke.mem_ker,← Hecke.component_apply]
  let ψ := Arch.idele k a
  have ho : Odd (orderOf ψ) := by rw [show orderOf ψ = d from (Arch.order k a).trans ha]; exact odd
  have h : ψ.parity v = 1 := by
    refine (ψ.parity_eq_or v).resolve_right fun hn => ?_
    have h' : ψ.parity v ^ orderOf ψ = 1 :=
      ψ.apply_pow_orderOf (Idele.single (.inf v) (-1))
    rw [hn,ho.neg_one_pow] at h'
    norm_num at h'
  change ψ.component (.inf v) x = 1
  rw [ψ.component_inf,h,ite_self]

/-- The finite ideal obtained by taking the least allowable level at every
finite place. The support is required to be exactly the nonzero exponents. -/
def represents (I : Ideal (𝓞 K₀)) : Prop :=
  ∃ (e : FinPlace K₀ → ℕ) (T : Finset (FinPlace K₀)),
    (∀ v r, e v ≤ r ↔ accepts L v r) ∧ (∀ v, v ∈ T ↔ 0 < e v) ∧
      I = ∏ v ∈ T, v.asIdeal ^ e v

theorem represents_iff {d : ℕ} (cyc : Cyclic d L) (I : Ideal (𝓞 K₀)) :
    represents L I ↔ I = condIdeal L := by
  obtain ⟨a,rfl,_⟩ := Character.exists_primitive L cyc
  rw [a.marked]
  let ψ := Arch.idele k a
  constructor
  · rintro ⟨e,T,h,s,rfl⟩
    have he : e = Cond.depth ψ := by
      funext v
      exact le_antisymm ((h v _).mpr ((depth a v _).mp le_rfl))
        ((depth a v _).mpr ((h v _).mp le_rfl))
    have ht : T = Cond.ram ψ := by
      ext v
      rw [s,he,Cond.positive]
    rw [ht,he]
    rfl
  · rintro rfl
    exact ⟨Cond.depth ψ,Cond.ram ψ,depth a,fun v => (Cond.positive ψ v).symm,rfl⟩

theorem unique {d : ℕ} (cyc : Cyclic d L) : ∃! I, represents L I := by
  exact ⟨_,(represents_iff L cyc _).mpr rfl,fun I h => (represents_iff L cyc I).mp h⟩

/-- No character or primitive generator occurs in this definition. -/
def bound (X : ℝ) : Prop :=
  (∀ (v : InfinitePlace K₀) (x : (Place.inf v).Completionˣ),
    Idele.single (.inf v) x ∈ subgroup (contains_base L)) ∧
  ∃ I : Ideal (𝓞 K₀), represents L I ∧ (I.absNorm : ℝ) ≤ X

theorem bound_iff {d : ℕ} (cyc : Cyclic d L) (odd : Odd d) (X : ℝ) :
    bound L X ↔ (conductor L : ℝ) ≤ X := by
  constructor
  · rintro ⟨_,I,h,hI⟩
    rw [(represents_iff L cyc _).mp h] at hI
    exact hI
  · intro h
    exact ⟨infinity L cyc odd,_,(represents_iff L cyc _).mpr rfl,h⟩

end MRField.NormTest
#print axioms MRField.NormTest.fixing
#print axioms MRField.NormTest.field_eq
#print axioms MRField.NormTest.norm_kernel
#print axioms MRField.NormTest.kernel
#print axioms MRField.NormTest.depth
#print axioms MRField.NormTest.infinity
#print axioms MRField.NormTest.represents_iff
#print axioms MRField.NormTest.unique
#print axioms MRField.NormTest.bound_iff

namespace CheckQuestionA
open MRField AlgebraicGeometry CategoryTheory Filter Module IntermediateField
open scoped Topology MonObj Classical

/-- The family specified directly by the base field and its norm subgroup. -/
def byNorm (k : Type) [Field k] [NumberField k] (p m : ℕ) (X : ℝ) :
    Set (IntermediateField k (AlgebraicClosure k)) :=
  {L | ∃ f : FiniteDimensional k L, IsGalois k L ∧ IsCyclic Gal(L/k) ∧
    finrank k L = p^m ∧ @NormTest.bound k _ _ L f X}

theorem byNorm_eq (k : Type) [Field k] [NumberField k] {p m : ℕ}
    (hp : p.Prime) (odd : 2 < p) (X : ℝ) :
    byNorm k p m X = family k p m X := by
  have hodd : Odd (p ^ m) := (hp.odd_of_ne_two (by omega)).pow
  ext L
  constructor
  · rintro ⟨f,g,c,d,h⟩
    have cyc : Cyclic (p^m) L := ⟨f,g,c,d⟩
    exact ⟨cyc,(NormTest.bound_iff L cyc hodd X).mp h⟩
  · rintro ⟨⟨f,g,c,d⟩,h⟩
    have cyc : Cyclic (p^m) L := ⟨f,g,c,d⟩
    exact ⟨f,g,c,d,(NormTest.bound_iff L cyc hodd X).mpr h⟩

theorem norm_points {k : Type} [Field k] [NumberField k]
    (V : Over (Spec (.of k))) [IsProper V.hom] [GeometricallyIntegral V.hom] [GrpObj V]
    {p m : ℕ} (hp : p.Prime) (odd : 2 < p) (hm : 0 < m) :
    Tendsto (fun X : ℝ =>
      (({L ∈ byNorm k p m X | Function.Bijective
        (fun P : SAV.spec k k ⟶ V => SAV.specMap (IsScalarTower.toAlgHom k k L) ≫ P)}.ncard : ℝ) /
        ((byNorm k p m X).ncard : ℝ))) atTop (𝓝 1) := by
  simp only [byNorm_eq k hp odd]
  let A : SAV.AbVar k := { sch := V }
  exact point_stability A hp odd hm

end CheckQuestionA
#check @CheckQuestionA.norm_points
#print axioms CheckQuestionA.byNorm_eq
#print axioms CheckQuestionA.norm_points
