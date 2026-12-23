import MRField.Release.ScoutHostSingle
import MRField.LiftChoice

/-!
# The actual trial yields a mark with its actual unit power

No relabeling or narrowing of the law of trials. The chosen power
is the reduction of the exponent that occurs in the same joint row.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
namespace MRScout.Orientation
open MRField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter Topology Function
open scoped Classical
open MRScout.Orient
open MRField.Auxiliary Local Place Finset IntermediateField MRField.Frobenius
open MRField.Ray MRField.Primes Prime.PIT
open MRField.Primes.Cells MRField.Sites MRField.Euler MRField.Symbols
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {n : ℕ} [NeZero n] {r : Nat.Primes} {h : K ≤ L}
  {p : ℕ} [Fact p.Prime]
  {v : FinPlace K} {A : Type} {s : Setup h n} {c : Atom K n → A}
  {U X : ℝ} {i j : ℕ} {I : Type} [Fintype I]
  {t : I → FinPlace K} {α : I → Kˣ}
  {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {R : Finset Nat.Primes} {ρ : GK L →* G}

variable (d : Shield s c t R U X i j) (hn : 1 < n) (hu : 0 < U)
    (hd : n ∣ N) (u : Trials L G N R U i j)

omit [Group G] [Fintype G] [NeZero N] in
theorem site : finPlace K (Frobenius.choose u.2.1) = (d.take hn hu hd u).val.1 :=
  at_prime h u.2.1

omit [Group G] [Fintype G] [NeZero N] in
theorem symbol_trial (a : Kˣ) (ha : (d.take hn hu hd u).val.1.abv a = 1) :
    (Auxiliary.factor s (d.take hn hu hd u).val).component (d.take hn hu hd u).val.1.place
      ((d.take hn hu hd u).val.1.place.algebraUnits a) =
      Orient.reading s.primitive (inc h)
        (globalFrob (d.avoid u.1.val (mem_segment.mp u.1.prop).2.2) u.2.1) a ^
          (ZMod.unitsMap hd u.2.2.2).val.val := by
  rw [local_symbol (d.take hn hu hd u) a ha]
  let _ := incAlg h
  have hz := d.safe _ (mem_segment.mp u.1.prop).2.2
  have unit : Ray.isUnitAt (d.take hn hu hd u).val.1 a := by
    rw [Ray.isUnitAt,Place.mem_subgroup_fin,Idele.diag_apply_val,Place.norm_algebraMap]
    exact ha
  exact Sites.indexMark_eval s.primitive hn (dvd_refl n) hz.clear hz.tame u.2.1 (ZMod.unitsMap hd u.2.2.2) a unit

omit [Group G] [Fintype G] [NeZero N] [Fact p.Prime] in
theorem stamped (hp : p ∣ n) :
    ∃ e : Single K p n (Frobenius.choose u.2.1),
      e.factor = Auxiliary.factor s (d.take hn hu hd u).val ∧ Marking (Frobenius.choose u.2.1) e s.primitive
        (inc h) (globalFrob (d.avoid u.1.val (mem_segment.mp u.1.prop).2.2) u.2.1) (ZMod.unitsMap hd u.2.2.2) := by
  obtain ⟨e,he⟩ := single hp hn hu (d.take hn hu hd u) u.2.1 rfl
  refine ⟨e,he,fun _ => rfl,Symbols.geo _ u.2.1,sizes h u.2.1,?_⟩
  intro a ha
  have hv := site d hn hu hd u
  rw [hv] at ha
  rw [he,hv]
  exact symbol_trial d hn hu hd u a ha

end MRScout.Orientation
#print axioms MRScout.Orientation.site
#print axioms MRScout.Orientation.symbol_trial
#print axioms MRScout.Orientation.stamped

