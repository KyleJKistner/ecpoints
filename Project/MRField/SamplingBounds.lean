import MRField.Release.ScoutAmbientWide
import MRField.Release.ScoutAmbientBase
import MRField.WideEscape

/-! # Choosing a smaller error allowance after the positive density is known -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6700
namespace MRField.Sampling
open MRChecks.Quotas MRScout.Residual.Blocks Ambient Isogeny Orbit Change Experiment
open Module Filter Topology
open scoped Classical
attribute [local instance] vector
variable {k : Type} [Field k] [NumberField k] {V : SAV.AbVar k}
    {p d l : ℕ} [hp : Fact p.Prime] (F₀ : FixedBase V p d l)
    {a b ε δ ρ : ℝ} {J q B c : ℕ} {P : Bounds}

structure Sufficient (δ ξ : ℝ) (B c q : ℕ) (P : Bounds) (N : Candidates V p d l) : Prop where
  total : (c : ℝ) ≤ P.D
  first : ∀ H : Block N, q + (Fintype.card F₀.group : ℝ) * Nat.log p (Nat.card H.H) ≤ P.M
  second : ∀ H : Block N, (((finrank (ZMod p) H.H + 1 : ℕ) : ℝ) * q) ≤ P.M
  mass : ∀ H : Block N, Nat.card F₀.group * Nat.card H.H ^ (Nat.card H.H * q) ≤ B
  error : ∀ H : Block N, Nat.card H.H / (p:ℝ)^q + ξ ≤ δ * tolerance P

def margins (a b : ℝ) (J : ℕ) (ρ δ ξ : ℝ) (B c q : ℕ) (P : Bounds) :=
  ∀ N : Candidates V p d l, SpaceFor a b J (budgetSize N) P ρ ∧
    Choices.Large (N := N) P ∧ Sufficient F₀ δ ξ B c q P N

theorem allowances (ha : 0 < a) (hb : 0 < b) (c : ℕ) :
    ∃ (J : ℕ) (ρ : ℝ), 0 < J ∧ 2*a ≤ b*J ∧ 0 < ρ ∧
      ∀ δ : ℝ, 0 < δ → ∃ (ξ : ℝ) (B q : ℕ) (P : Bounds), 0 < ξ ∧
        margins F₀ a b J ρ δ ξ B c q P := by
  obtain ⟨J,t,σ,ρ,P₀,hJ,long,_,hr,all⟩ := wide_constants V p d l F₀.group ha hb c
  obtain ⟨b₀,bound⟩ := common_maximum V p d l
  refine ⟨J,ρ,hJ,long,hr,fun δ hδ => ?_⟩
  let ξ := δ * tolerance P₀ / 2
  have hx : 0 < ξ := half_pos (mul_pos hδ (tol_pos P₀))
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt ((b₀ : ℝ)/ξ) hp'
  have small : (b₀ : ℝ) / (p:ℝ)^q ≤ ξ :=
    (div_le_iff₀ (by positivity : 0 < (p:ℝ)^q)).mpr ((div_lt_iff₀' hx).mp hq).le
  let P : Bounds := { P₀ with
    M := max (q + (Fintype.card F₀.group : ℝ)*b₀) (((b₀ : ℝ)+1)*q)
    mpos := le_trans (by positivity) (le_max_left _ _) }
  obtain ⟨B,hB⟩ := bounded_family (fun N : Candidates V p d l => fun H : Block N =>
    Nat.card F₀.group * Nat.card H.H ^ (Nat.card H.H * q))
  refine ⟨ξ,B,q,P,hx,fun N => ?_⟩
  obtain ⟨room,large,size⟩ := all N
  refine ⟨⟨room.supply,room.short,room.rate,room.cheap⟩,
    ⟨large.one,large.start,large.deep,large.width⟩,
    ⟨size.total,?_,?_,hB N,?_⟩⟩
  · intro H
    have h := bound N H
    unfold tally at h
    have ht : Nat.log p (Nat.card H.H) ≤ b₀ := by omega
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht)
      (Nat.cast_nonneg _))).trans (le_max_left _ _)
  · intro H
    have h := bound N H
    unfold tally at h
    have ht : finrank (ZMod p) H.H ≤ b₀ := by omega
    rw [Nat.cast_add,Nat.cast_one]
    exact (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr ht) le_rfl)
      (Nat.cast_nonneg _)).trans (le_max_right _ _)
  intro H
  have h := bound N H
  unfold tally at h
  have ht : Nat.card H.H ≤ b₀ := by omega
  have cmp := div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity : 0 ≤ (p : ℝ)^q)
  exact (add_le_add (cmp.trans small) le_rfl).trans (add_halves (δ*tolerance P₀)).le

end MRField.Sampling
#print axioms MRField.Sampling.allowances
