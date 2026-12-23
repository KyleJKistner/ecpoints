import MRField.Level
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Bounded index on a simple tower

Normalize a subgroup by requiring that it miss some element of the first
level. Unbounded normalized subgroups would have a limit containing an
entire primitive compatible tower. All limits are taken in finite sets.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace QADuality.Lattices
open MRField Filter
open scoped Classical
variable {M G : Type} [AddCommGroup M] (D : AddMonoid.End M) (ρ : G → M → M)

def Stable (H : AddSubgroup M) : Prop :=
  (∀ z, z ∈ H → D z ∈ H) ∧ ∀ g z, z ∈ H → ρ g z ∈ H

theorem power_mem {H : AddSubgroup M} (h : ∀ z, z ∈ H → D z ∈ H)
    {y : M} (hy : y ∈ H) (m : ℕ) : (D^m) y ∈ H := by
  induction m with
  | zero => simpa only [pow_zero,AddMonoid.End.one_apply]
  | succ m ih => rw [pow_succ',end_mul]; exact h _ ih

theorem trim {H : AddSubgroup M} (h : ∀ z, z ∈ H → D z ∈ H)
    (i m : ℕ) {y : M} (hy : y ∈ H) (ne : (D^i) y ≠ 0) (kill : (D^m) y = 0) :
    ∃ x ∈ H, (D^i) x ≠ 0 ∧ (D^(i+1)) x = 0 := by
  induction m generalizing y with
  | zero =>
    rw [pow_zero,AddMonoid.End.one_apply] at kill
    exact (ne (by rw [kill,map_zero])).elim
  | succ m ih =>
    by_cases hx : (D^(i+1)) y = 0
    · exact ⟨y,hy,ne,hx⟩
    rw [pow_succ,end_mul] at hx kill
    exact ih (h _ hy) hx kill

private def limitGroup (f : Ultrafilter ℕ) (H : ℕ → AddSubgroup M) : AddSubgroup M where
  carrier := {x | ∀ᶠ i in f, x ∈ H i}
  zero_mem' := .of_forall fun i => (H i).zero_mem
  add_mem' := by
    intro x y hx hy
    exact Filter.Eventually.mono (Filter.Eventually.and hx hy) fun i hi =>
      (H i).add_mem hi.1 hi.2
  neg_mem' := by
    intro x hx
    exact Filter.Eventually.mono hx fun i hi => (H i).neg_mem hi

def Detects : Prop := ∀ H : AddSubgroup M, Stable D ρ H →
    ∀ v : ℕ → M, v 0 = 0 → v 1 ≠ 0 → (∀ n, D (v (n+1)) = v n) →
      (∀ n, v n ∈ H) → level D 1 ≤ H

private theorem limit_detects (fin : ∀ n, Finite (level D n)) (test : Detects D ρ)
    (H : ℕ → AddSubgroup M) (hs : ∀ i, Stable D ρ (H i))
    (u : ℕ → ℕ → M) (hu : ∀ i n, u i n ∈ H i)
    (hl : ∀ i n, u i n ∈ level D n) (hne : ∀ i, u i 1 ≠ 0)
    (step : ∀ i n, n ≤ i → D (u i (n+1)) = u i n) : ∃ i, level D 1 ≤ H i := by
  let f := Ultrafilter.of (atTop : Filter ℕ)
  have digit (n : ℕ) : ∃ z : M, ∀ᶠ i in f, u i n = z := by
    let := fin n
    obtain ⟨z,hz⟩ := (Ultrafilter.eventually_exists_iff (f := f)
      (P := fun (z : level D n) i => u i n = z.val)).mp
        (.of_forall fun i => ⟨⟨_,hl i n⟩,rfl⟩)
    exact ⟨z.val,hz⟩
  choose v hv using digit
  have s : Stable D ρ (limitGroup f H) :=
    ⟨fun _ hz => Filter.Eventually.mono hz fun i hi => (hs i).1 _ hi,
     fun g _ hz => Filter.Eventually.mono hz fun i hi => (hs i).2 g _ hi⟩
  have bound : level D 1 ≤ limitGroup f H := by
    apply test _ s v
    · obtain ⟨i,hi⟩ := (hv 0).exists
      have h := hl i 0
      rw [level.zero,AddSubgroup.mem_bot,hi] at h
      exact h
    · obtain ⟨i,hi⟩ := (hv 1).exists
      exact hi ▸ hne i
    · intro n
      have hi : ∀ᶠ i in f, n ≤ i := (eventually_ge_atTop n).filter_mono
        (Ultrafilter.of_le _)
      obtain ⟨i,h1,h2,le⟩ := ((hv (n+1)).and ((hv n).and hi)).exists
      rw [← h1,← h2,step i n le]
    · exact fun n => (hv n).mono fun i hi => hi ▸ hu i n
  let := fin 1
  have all : ∀ᶠ i in f, ∀ z : level D 1, z.val ∈ H i :=
    eventually_all.mpr fun z => bound z.prop
  obtain ⟨i,hi⟩ := all.exists
  exact ⟨i,fun z hz => hi ⟨z,hz⟩⟩

theorem uniform (exh : ∀ y, ∃ m : ℕ, (D^m) y = 0)
    (fin : ∀ n, Finite (level D n)) (test : Detects D ρ) :
    ∃ N, ∀ H : AddSubgroup M, Stable D ρ H → ¬ level D 1 ≤ H → H ≤ level D N := by
  by_contra! h
  choose H hs miss large using h
  have atHeight (i : ℕ) : ∃ x ∈ H i, (D^i) x ≠ 0 ∧ (D^(i+1)) x = 0 := by
    obtain ⟨y,hy,ne⟩ := SetLike.not_le_iff_exists.mp (large i)
    obtain ⟨m,hm⟩ := exh y
    exact trim D (hs i).1 i m hy ne hm
  choose y hy ne kill using atHeight
  let u := fun i n : ℕ => if n ≤ i+1 then (D^(i+1-n)) (y i) else 0
  suffices ∃ i, level D 1 ≤ H i from this.elim fun i hi => miss i hi
  apply limit_detects D ρ fin test H hs u
  · intro i n
    unfold u
    split
    · exact power_mem D (hs i).1 (hy i) _
    · exact (H i).zero_mem
  · intro i n
    rw [level.mem]
    unfold u
    split
    · rw [← end_mul,← pow_add,show n + (i+1-n) = i+1 by omega,kill]
    · rw [map_zero]
  · intro i
    simpa only [u,ite_eq_left (show 1 ≤ i+1 by omega),Nat.add_sub_cancel] using ne i
  · intro i n h
    unfold u
    rw [ite_eq_left (by omega),ite_eq_left (by omega),show i+1-n = (i+1-(n+1))+1 by omega,
      pow_succ',end_mul]

#print axioms trim
#print axioms uniform

end QADuality.Lattices
