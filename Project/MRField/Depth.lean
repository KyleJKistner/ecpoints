import OAI.NumberTheory.Transcendence.Arith.CFT.HeckeExt

/-!
# Conductor at a finite place

The step is the inverse absolute value of a uniformizer. Thus at
level r+1 we test v(x-1) > r. This applies to wild places too.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Cond
variable {K : Type} [Field K] [NumberField K] (ψ η : Hecke K) (v : FinPlace K)

def close (x : v.place.Completionˣ) : ℕ → Prop
  | 0 => True
  | r+1 => ‖x.val - 1‖ < v.step⁻¹ ^ r

def kills (n : ℕ) : Prop :=
  ∀ x ∈ (Place.fin v).subgroup, close v x n → ψ.component (.fin v) x = 1

theorem mono : Monotone (kills ψ v) := by
  rintro (_|i) (_|j) h
  · exact le_rfl
  · exact fun hx x hx' _ => hx x hx' trivial
  · omega
  intro hx x h' he
  exact hx x h' (lt_of_lt_of_le he (pow_le_pow_of_le_one
    (inv_nonneg.mpr v.step_pos.le) (inv_lt_one_of_one_lt₀ v.one_lt_step).le
    (Nat.le_of_succ_le_succ h)))

theorem bounded : ∃ n, kills ψ v n := by
  let χ := ψ.component (.fin v)
  have op : IsOpen (Units.val '' (χ.ker : Set v.place.Completionˣ)) :=
    Units.isOpenEmbedding_val.isOpenMap _ χ.isOpen_ker
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_iff.mp op 1 ⟨1, χ.ker.one_mem, rfl⟩
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ v.one_lt_step)
  refine ⟨r+1,fun x _ hx => ?_⟩
  obtain ⟨y,hy,he⟩ := h (show x.val ∈ Metric.ball 1 ε by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_trans hx hr)
  exact (Units.ext he : y = x) ▸ (show χ y = 1 from hy)

def depth : ℕ := Nat.find (bounded ψ v)

theorem spec {n : ℕ} : depth ψ v ≤ n ↔ kills ψ v n :=
  ⟨fun h => mono ψ v h (Nat.find_spec (bounded ψ v)), Nat.find_min' _⟩

theorem zero : depth ψ v = 0 ↔ ψ.Unramified v := by
  rw [← Nat.le_zero, spec]
  exact ⟨fun h x hx => h x hx trivial,fun h x hx _ => h x hx⟩

@[simp] theorem depth_one : depth (1 : Hecke K) v = 0 := (zero _ v).mpr (by simp)

theorem div_le : depth (ψ / η) v ≤ max (depth ψ v) (depth η v) := by
  rw [spec]
  intro x hx h
  have ha := (spec ψ v).mp (le_max_left _ (depth η v)) x hx h
  have hb := (spec η v).mp (le_max_right (depth ψ v) _) x hx h
  rw [Hecke.component_div, Char.div_apply, ha, hb, div_one]

theorem pow_le (i : ℕ) : depth (ψ ^ i) v ≤ depth ψ v := by
  rw [spec]
  intro x hx h
  rw [Hecke.component_pow, Char.pow_apply, (spec ψ v).mp le_rfl x hx h, one_pow]

def ram : Finset (FinPlace K) :=
  (show {v : FinPlace K | ¬ ψ.Unramified v}.Finite from ψ.eventually_unramified).toFinset

@[simp] theorem mem_ram : v ∈ ram ψ ↔ ¬ ψ.Unramified v := by simp [ram]

theorem positive : 0 < depth ψ v ↔ v ∈ ram ψ := by
  rw [Nat.pos_iff_ne_zero, ne_eq,zero,mem_ram]

end Cond
end MRField
