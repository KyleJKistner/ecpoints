import MRField.Release.QACornerGrid
import MRField.Release.QACornerEdges
import MRField.Release.QACornerSwitch

/-! # The actual signed grid switch

Both signs give the same comparison. The switch can be read at any
base, as long as the two rows change only in the marked direction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8700
namespace QACorner.Grid
open MRField MRField.Orbit Finset QAInterp
open OAI.NumberTheory.Transcendence.Arith.CFT
open MRChecks.Power MRChecks.Interpolation
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    {p t m l M : ℕ} [hp : Fact p.Prime]
    (F : QAInterp.Grid K p m t l M) (u v : Fin l → Fin M)
    (b : Bool) (z : Fin l) (J : Finset (Fin l))
local notation "G" => SAV.GK K
local notation "π" => Coeff.pi p t
local notation "T" => QAInterp.Trace A p t
local notation "D" => insert z J
local notation "η" => atVertex F u v b
local notation "sig" => actSign p t b
local notation "B" => QAInterp.base F u v sig (actionOn A p t)
local notation "q" => trace A p t
local notation "a" => QAInterp.slope F u v sig
local notation "X" => QAInterp.shifted F u v sig (actionOn A p t) (values A F u v b)

theorem edge_coordinate (g : G) (i : Fin l) :
    coordinate (η ∅ g / η {i} g) (residue p t (a g i)) := by
  have e : QAInterp.switch F u v sig i g = η ∅ g / η {i} g := by
    change (η {i} g)⁻¹ / (η ∅ g)⁻¹ = _
    rw [inv_div_inv]
  exact coordinate_sum _ _ ((QAInterp.exponent_eq _).trans e)

omit hp in
theorem ratio (new old : Fin l → Fin M) (hn : new z = v z) (ho : old z = u z)
    (other : ∀ i, i ≠ z → new i = old i) :
    F.χ new / F.χ old = F.χ (vertex u v {z}) / F.χ (vertex u v ∅) := by
  apply (Arch.idele K).injective
  rw [F.change,F.change]
  apply prod_congr rfl
  intro i _
  by_cases eq : i = z
  · subst i
    simp [vertex,hn,ho]
  simp [vertex,eq,other i eq]

variable {A F u v b z J} (P : Side A F u v b z J)

theorem Side.edges : P.panel.Edges :=
  fun g i _ => edge_coordinate F u v b g i

theorem Side.marked (bound : t ≤ m) (new old : Fin l → Fin M)
    (hn : new z = v z) (ho : old z = u z) (other : ∀ i, i ≠ z → new i = old i) :
    P.facets.Switch (p^(m+1)) (F.χ new / F.χ old) := by
  rw [ratio F u v z new old hn ho other]
  refine ⟨fun g => η ∅ g / η {z} g,fun g => edge_coordinate F u v b g z,?_⟩
  have d := F.order (vertex u v ∅)
  have e := F.order (vertex u v {z})
  cases b
  · right
    intro g
    change asRoot (Character.rotation d g / Character.rotation e g) ^ (p^t) = _
    rw [ratio_power d e bound]
    simp only [Char.div_apply,div_pow,inv_div]
  · left
    intro g
    change asRoot ((Character.rotation d g)⁻¹ / (Character.rotation e g)⁻¹) ^ (p^t) = _
    rw [inv_div_inv]
    exact ratio_power e d bound g

omit hp in
theorem inverse_char :
    atVertex F u v true = (atVertex F u v false)⁻¹ := by
  funext I
  apply MonoidHom.ext
  intro g
  rfl

end QACorner.Grid
#print axioms QACorner.Grid.edge_coordinate
#print axioms QACorner.Grid.ratio
#print axioms QACorner.Grid.Side.edges
#print axioms QACorner.Grid.Side.marked
#print axioms QACorner.Grid.inverse_char
