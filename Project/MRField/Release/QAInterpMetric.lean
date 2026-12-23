import MRField.Release.QAInterpQuiet

/-! Finiteness from point separation on a good projective model.
The coordinate data can be any finite residue target separating units
to distance less than 1. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000

namespace QAInterp
open MRField OAI.NumberTheory.Transcendence SAV OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness
open scoped Classical

def algebraicFixed (X : AV) (p : ℕ) (σ : AutC) : Set X :=
  {x | X.Rat alg x ∧ (∃ n : ℕ, (p^n) • x = 0) ∧ X.act σ x = x}

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic]
    {r : Nat.Primes} {e : Pad r} {p : ℕ} {σ : AutC}

theorem same_disk (unit : X.slack (.fin e) = 1) (away : ¬ r.val ∣ p)
    {x y : X} (hx : ∃ n : ℕ, (p^n) • x = 0) (hy : ∃ n : ℕ, (p^n) • y = 0)
    (close : X.chord (.fin e) x y < 1) : x = y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have hn := (World.v_nat_unit e (p^(a+b))).mpr (fun h => away (r.prop.dvd_of_dvd_pow h))
  apply X.eq_of_nsmul_eq unit hn _ close
  calc
    (p^(a+b)) • x = 0 := by rw [add_comm a b,pow_add,mul_smul,ha,smul_zero]
    _ = (p^(a+b)) • y := by rw [pow_add,mul_smul,hb,smul_zero]

def FixedUnit (e : Pad r) (σ : AutC) := {x : qbar // (World.fin e).v x.val ≤ 1 ∧ σ x.val = x.val}

omit [MetricKit] [X.Standard] [X.Algebraic] in
def affineUnit (stable : X.Stable σ) (y : algebraicFixed X p σ)
    {i : X.ι} (hi : X.Peak (.fin e) y.val i) (j : X.ι) : FixedUnit e σ := by
  have eq (a : X.ι) : σ (X.coord y.val a) = X.coord y.val a :=
    (stable.coord_act y.val a).symm.trans (congrArg (fun t : X => X.coord t a) y.prop.2.2)
  refine ⟨⟨X.aff y.val i j,div_mem (y.prop.1 j) (y.prop.1 i)⟩,hi.aff_le j,?_⟩
  change σ (X.coord y.val j / X.coord y.val i) = _
  rw [map_div₀,eq,eq]
  rfl

theorem finite_of_disks (stable : X.Stable σ)
    (unit : X.slack (.fin e) = 1) (away : ¬ r.val ∣ p)
    {R : Type} [Finite R] (resid : FixedUnit e σ → R)
    (sep : ∀ x y, resid x = resid y → (World.fin e).v (x.val.val - y.val.val) < 1) :
    (algebraicFixed X p σ).Finite := by
  let S := algebraicFixed X p σ
  choose i hi using fun y : S => X.exists_peak (.fin e) y.val
  let digit (y : S) (j : X.ι) : R := resid (affineUnit X stable y (hi y) j)
  let code (y : S) : X.ι × (X.ι → R) := (i y,digit y)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective code
  intro x y h
  have he : i x = i y := congrArg Prod.fst h
  apply Subtype.ext
  apply same_disk X unit away x.prop.2.1 y.prop.2.1
  apply (X.chord_le_aff (.fin e) (hi x).ne y.val).trans_lt
  rw [World.loss_ultra,one_mul]
  apply World.sup_lt _ one_pos
  intro j
  have hc := sep (affineUnit X stable x (hi x) j) (affineUnit X stable y (hi y) j)
    (congrFun (congrArg Prod.snd h) j)
  change (World.fin e).v (X.aff x.val (i x) j - X.aff y.val (i y) j) < 1 at hc
  rw [← he] at hc
  exact hc

end QAInterp
#print axioms QAInterp.same_disk
#print axioms QAInterp.finite_of_disks
