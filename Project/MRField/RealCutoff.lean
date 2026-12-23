import MRField.Release.MRGeometry.BaseQuestion

/-! # Density in real conductor balls and bijectivity of the map on full point groups -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace MRField
open Filter SAV
open scoped Classical Topology
variable {k : Type} [Field k] [NumberField k] (A : AbVar k)

namespace RealCutoff

def ball (k : Type) [Field k] [NumberField k] (d : ℕ) (x : ℝ) : Set (Ext k) :=
  {L | Cyclic d L ∧ (conductor L : ℝ) ≤ x}

theorem ball_eq (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ball k d x = fields k d ⌊x⌋₊ := by
  ext L
  exact and_congr_right fun _ => (Nat.le_floor_iff hx).symm

def unchanged (L : Ext k) : Prop :=
  Function.Bijective (A.map (IsScalarTower.toAlgHom k k L))

theorem unchanged_eq : unchanged A = Stable A := by
  funext L
  exact propext ⟨fun h => h.2,fun h => ⟨A.map_injective _,h⟩⟩

def density (p a : ℕ) : Prop :=
  Tendsto (fun x : ℝ => fraction (ball k (p^a) x) (unchanged A)) atTop (𝓝 1)

theorem iff_question (p a : ℕ) : density A p a ↔ QuestionA A p a := by
  unfold density QuestionA
  rw [unchanged_eq]
  constructor
  · intro h
    have ht := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine ht.congr ?_
    intro n
    simp only [Function.comp_apply,ball_eq _ (Nat.cast_nonneg n),Nat.floor_natCast]
  · intro h
    refine (h.comp (tendsto_nat_floor_atTop (α := ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Function.comp_apply,ball_eq _ hx]

theorem embedded {p a : ℕ} (hp : p ≠ 0) :
    density A p a ↔ QuestionA (MRGeometry.Base.view A) p a :=
  (iff_question A p a).trans (MRGeometry.Base.question A hp a)

end RealCutoff
end MRField
#print axioms MRField.RealCutoff.iff_question
#print axioms MRField.RealCutoff.embedded
