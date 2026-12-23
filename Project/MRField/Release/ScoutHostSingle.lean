import MRField.SingleLocal
import MRField.Release.ScoutOrientPowers

/-!
# Extract the exact single-place data from a split opening

The reserve and all other finite places are handled by the existing
lifting rule. The residue size and exact order are properties of the
input opening. No new condition is imposed on the character.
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

theorem support (hn : 1 < n) (hu : 0 < U) (w : Opening (kind s c) s.S U i j none)
    (v : FinPlace K) (hv : v ≠ w.val.1) : (Auxiliary.factor s w.val).Unramified v := by
  by_cases hS : v ∈ s.S
  · intro x _
    rw [reserved hn hu w _ (in_region.mpr hS)]
    rfl
  exact elsewhere w.val w.prop.2 hS (Ne.symm hv)

theorem at_prime (h : K ≤ L) (x : ↥(ones L r)) :
    finPlace K (Frobenius.choose x) = x.val.comap (inc h) := by
  rw [← comap_finPlace _ h,Frobenius.chosen]

theorem sizes (h : K ≤ L) (x : ↥(ones L r)) :
    resCard L (Frobenius.choose x) = resCard K (Frobenius.choose x) := by
  rw [resCard_eq_absNorm,resCard_eq_absNorm,Frobenius.chosen,at_prime h x]
  exact (one_norm _ (mem_filter.mp x.prop).2).symm

omit [Fact p.Prime] in
theorem single (hp : p ∣ n) (hn : 1 < n) (hu : 0 < U)
    (w : Opening (kind s c) s.S U i j none) (x : ↥(ones L r))
    (hw : x.val.comap (inc h) = w.val.1) :
    ∃ d : Single K p n (Frobenius.choose x), d.factor = Auxiliary.factor s w.val := by
  have hh := (at_prime h x).trans hw
  have tame := s.fixed.regular.tame _ w.prop.2
  have he : w.val.1.resPrime.val = r.val := by
    rw [← hh,resPrime_finPlace]
  have divides : n ∣ resCard K (Frobenius.choose x) - 1 := by
    rw [resCard_eq_absNorm,hh,← hw,one_norm _ (mem_filter.mp x.prop).2]
    apply Primes.reduce s.primitive
    rw [← hw,FinPlace.resPrime_comap] at tame
    exact tame
  obtain ⟨a,ha⟩ := divides
  have pos : 1 ≤ resCard K (Frobenius.choose x) := by
    rw [resCard_eq_absNorm]
    exact Cond.qpos _
  have order : orderOf (Orient.units (finPlace K (Frobenius.choose x))
      (Auxiliary.factor s w.val)) = n := by
    rw [hh]
    exact (congrArg orderOf (s.s.ok _ w.prop.2 w.val.2).2).trans
      (kind_at hu w.prop.1).2.2.2
  refine ⟨⟨a,?_,hp,?_,Auxiliary.factor s w.val,(s.s.ok _ w.prop.2 w.val.2).1.1,
    ?_,order⟩,rfl⟩
  · intro d
    exact tame (he.symm ▸ dvd_trans d hp)
  · rw [← ha,Nat.sub_add_cancel pos]
  · rw [hh]
    exact support hn hu w

theorem local_symbol (w : Opening (kind s c) s.S U i j none)
    (a : Kˣ) (ha : w.val.1.abv a = 1) :
    (Auxiliary.factor s w.val).component w.val.1.place (w.val.1.place.algebraUnits a) =
      Ray.symbol w.val.2 a := by
  have hu : Ray.isUnitAt w.val.1 a := by
    rw [Ray.isUnitAt,Place.mem_subgroup_fin,Idele.diag_apply_val,Place.norm_algebraMap]
    exact ha
  rw [Ray.symbol_of_unit _ hu,← (s.s.ok _ w.prop.2 w.val.2).2]
  rfl

end MRScout.Orientation
#print axioms MRScout.Orientation.support
#print axioms MRScout.Orientation.at_prime
#print axioms MRScout.Orientation.sizes
#print axioms MRScout.Orientation.single
#print axioms MRScout.Orientation.local_symbol

