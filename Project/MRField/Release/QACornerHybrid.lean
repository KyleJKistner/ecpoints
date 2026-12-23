import MRField.Release.QACornerUnramified
import MRField.Release.QACornerGeometry

/-! # Keep geometric tests on the finite list and use inertia elsewhere

The latter test contains every proper cochain unramified there, even
when the twists of their Frobenius actions differ. Its interpretation
on global crossed cochains is established separately.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7800
namespace QACorner.Kummer
open MRField MRField.Arch MRField.Orbit MRScout.Lattice
open OAI.NumberTheory.Transcendence Arith Arith.Local
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    {p t : ℕ} [Fact p.Prime] (φ : SAV.GK K →* Indices p t) (hc : IsLocallyConstant φ)
    (S : Set (FinPlace (number K))) (o e i : Point)
local notation "op" => Primary.operator p (Change.D A p t K)
local notation "sur" => primary_onto A φ hc

def Keep (S : Set (FinPlace (number K))) (o e i : Point) : Prop :=
  Point.place K i ∈ S ∨ i = o ∨ i = e

def inertiaSet (K : Type) [Field K] [NumberField K] (i : Point) : Set (Point.group K i) :=
  {v | v.val ∈ inertia i.1.val}

def hybrid : LocalRule op (Point.group K i) :=
  if Keep S o e i then original A φ hc i else LocalRule.unramified (inertiaSet K i) sur

theorem hybrid_preserved {R : AddMonoid.End (AddCommGroup.primaryComponent (Change.fibre A p t K) p)}
    (ret : Keep S o e i → (original A φ hc i).Preserves R) :
    (hybrid A φ hc S o e i).Preserves R := by
  unfold hybrid
  split
  · exact ret ‹_›
  · exact LocalRule.preserves_unramified _ _ _

variable {N : Type} [AddCommGroup N] {E : AddMonoid.End N} {l : ℕ}
    (s : Scale (Primary.operator p (Change.D A p t K)) E l)
    {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    (q : Readings (Coeff.pi p t) V E)

abbrev projectedHybrid (a : Point) := (hybrid A φ hc S o e a).push s.out s.forward

abbrev conditionsOn : Point.Conditions K (Coeff.O p t) V :=
  fun a => q.condition (projectedHybrid A φ hc S o e s a)

theorem retained (h : Keep S o e i) :
    conditionsOn A φ hc S o e s q i = working A φ hc s q i := by
  unfold conditionsOn projectedHybrid hybrid
  rw [ite_eq_left h]

theorem outside_iff (out : ¬ Keep S o e i) (sep : q.Separates) {x : Point.group K i → V} :
    x ∈ conditionsOn A φ hc S o e s q i ↔
      ∀ g : Point.group K i, g.val ∈ inertia i.1.val → x g = 0 := by
  unfold conditionsOn projectedHybrid hybrid
  rw [ite_eq_right out]
  exact LocalRule.unramified_iff (inertiaSet K i) sur s q sep

end QACorner.Kummer
#print axioms QACorner.Kummer.hybrid_preserved
#print axioms QACorner.Kummer.retained
#print axioms QACorner.Kummer.outside_iff
