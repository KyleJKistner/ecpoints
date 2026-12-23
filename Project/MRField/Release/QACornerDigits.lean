import MRField.Release.QACornerResidue
import MRField.Release.ScoutTopPair

/-! Upper and lower coefficient maps on the actual parameter kernels.
The upper projection determines its own first digit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace QACorner
open MRField MRScout.Scalar Finset MRChecks MRChecks.Expansion MRChecks.Action
variable {ι G U M : Type} [DecidableEq ι] [Group G] [TopologicalSpace G]
    {p t : ℕ} [Fact p.Prime] [AddCommGroup U] [Module (Coeff.O p t) U]
    [AddCommGroup M] {D : AddMonoid.End M} {ρ : DiscreteAction G M}
    {z : ι} {J : Finset ι}
    {F : Facets (Coeff.pi p t) z J G U}
    {L : ρ.stable D}

structure Projection (F : Facets (Coeff.pi p t) z J G U) (L : ρ.stable D) where
  hi : U →+ level D (1+(#J+1))
  step : ∀ x, (hi (Coeff.pi p t • x)).val = D (hi x).val
  upper : ∀ g x, (level.action (1+(#J+1)) L).act g (hi x) =
    hi (factor (Coeff.pi p t) (F.a g) (insert z J) (z::J.toList) • F.base g x)

namespace Projection
variable (X : Projection F L)
local notation "π" => Coeff.pi p t

def red := (level.reduce D 1 (#J+1)).comp X.hi

theorem shift_val (x : U) (i : ℕ) : (X.hi (π^i • x)).val = (D^i) (X.hi x).val := by
  induction i with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ i ih => rw [pow_succ' π i,mul_smul,X.step,ih,pow_succ' D i,end_mul]

theorem shift_hi (x : U) (i : ℕ) :
    X.hi (π^i • x) = shift D (1+(#J+1)) i (X.hi x) :=
  Subtype.ext (X.shift_val x i)

theorem last (x : U) : X.hi (π^(#J+1) • x) = inject D 1 (#J+1) (X.red x) :=
  Subtype.ext (X.shift_val x _)

theorem kills (x : U) (h : x ∈ Power.multiples π (#J+2) U) : X.hi x = 0 := by
  obtain ⟨u,rfl⟩ := h
  apply Subtype.ext
  rw [X.shift_val,show #J + 2 = 1 + (#J + 1) by omega]
  exact (X.hi u).property

theorem red_pi (x : U) : X.red (π • x) = 0 := by
  apply Subtype.ext
  change (D^(#J+1)) (X.hi (π • x)).val = 0
  rw [X.step,← end_mul,← pow_succ,show #J + 1 + 1 = 1 + (#J + 1) by omega]
  exact (X.hi x).property

theorem low (g : G) (x : U) :
    X.red (F.base g x) = (level.action 1 L).act g (X.red x) := by
  let f := factor π (F.a g) (insert z J) (z::J.toList)
  have e (l : List ι) (v : U) :
      X.red (factor π (F.a g) (insert z J) l • v) = X.red v := by
    induction l with
    | nil => rw [factor,one_smul]
    | cons i l ih =>
      rw [factor,mul_smul]
      split
      · rw [add_smul,one_smul,mul_smul,map_add,X.red_pi,add_zero,ih]
      · rw [one_smul,ih]
  rw [← e (z::J.toList) (F.base g x)]
  change level.reduce D 1 (#J+1) (X.hi (f • F.base g x)) = _
  unfold f
  rw [← X.upper]
  exact reduce_act L 1 (#J+1) g (X.hi x)

variable [Module (ZMod p) (level D 1)]

abbrev levels :
    letI := action (level.action 1 L)
    letI := action (level.action (1+(#J+1)) L)
    Levels F (residue p t) (level D 1) (level D (1+(#J+1))) := by
  letI := action (level.action 1 L)
  letI := action (level.action (1+(#J+1)) L)
  exact ⟨residue_pi p t,X.red,residue_smul X.red X.red_pi,X.hi,X.kills,X.low,X.upper⟩

theorem last_digit (x : U) :
    letI := action (level.action 1 L)
    letI := action (level.action (1+(#J+1)) L)
    letI := X.levels.oldAction
    finalDigit X.levels.box x = inject D 1 (#J+1) (X.red x) :=
  X.last x

end Projection
end QACorner
#print axioms QACorner.Projection.levels
#print axioms QACorner.Projection.low
#print axioms QACorner.Projection.last_digit
#print axioms QACorner.Projection.shift_hi
