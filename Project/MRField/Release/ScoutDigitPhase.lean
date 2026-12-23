import MRField.Release.ScoutDigitCompare

/-!
# The last implication in the punctured-box proof

This is a cochain criterion for the zero phase. It accepts independent
local embeddings and does not ask for a global lift of the local changes.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7300
namespace MRScout.Digit
open MRField MRScout.Tower MRScout.Reduction MRScout.Scalar
open MRChecks.Cochains MRField.Arch ECPoints.Global
open OAI.NumberTheory.Transcendence Arith Arith.CentralLift
open Function Filter Topology
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {D : AddMonoid.End M} {F : AddMonoid.End N}
  {r c p : ℕ} [Fact p.Prime]
local notation "U" => (AlgebraicClosure K)ˣ
local notation "G" => SAV.GK K
local notation "χ" => MonoidHom.comp (tateLine (number K) p) (MulEquiv.toMonoidHom (group K))
local notation "σ" => spin (F := K) (L := AlgebraicClosure K)
variable {P : Family D (Additive (AlgebraicClosure K)ˣ)} (f : Cover P F c)
  (h : ∀ x : level D r, p • x = 0)

  {α : DiscreteAction (SAV.GK K) M} {β : DiscreteAction (SAV.GK K) N}
  (L : α.stable D) (H : β.stable F) {n : ℕ}
  (δ : SAV.GK K → level D (r+n)) (y : SAV.GK K → level F (r+n))
  (b : SAV.GK K → SAV.GK K → ZMod p)
local notation "ρ" => level.action (r+n) H
open MRScout.UnitLocal Arith.Local
variable {ℓ q : ℕ} [Fact ℓ.Prime] [Fact q.Prime]
  (ι : qbar →+* Qpbar ℓ) (κ : qbar →+* Qpbar q)
local notation "J" => number K
local notation "z" => Across.archive (corrected f H δ y b)

theorem phase (hr : 0 < r) (odd : 2 < p) (eqs : Equations f h L H δ y b)
    (ne : finPlace J ι ≠ finPlace J κ) {old fresh : ZMod p}
    (first : AnyPlace.term ι z (-1) old) (second : AnyPlace.term κ z 1 fresh)
    (away : ∀ v, v ≠ finPlace J ι → v ≠ finPlace J κ →
      AnyPlace.zeroAt v z ∨ unramified (pointAt v) z) :
    fresh - old = 0 := by
  obtain ⟨ld,ly,lb,e,hy,a,hd,hb⟩ := eqs
  have continuity := Across.lc (lc f H δ y b ld ly lb)
  have cycle := Across.cycle (closed f h L H δ y b e hy a hd hb)
  have bound := Across.kills (kills f H δ y b (n+1) (Nat.succ_pos n) (high h hr n))
  apply sub_eq_zero.mpr
  apply AnyPlace.equal odd (n+1) continuity cycle bound ne first second
  intro v v₀ v₁
  rcases away v v₀ v₁ with ht|hu
  · exact ht
  exact AnyPlace.on_place v (finPlace_pointAt v)
    (of_unramified (pointAt v) z continuity cycle bound hu)

omit [Fact p.Prime] in
theorem first_level {G₀ : Type} [Group G₀] [TopologicalSpace G₀] {e : ℕ}
    {δ₀ : DiscreteAction G₀ M} (ram : Ramified δ₀ D p e) (x : level D 1) : p • x = 0 :=
  Subtype.ext (by
    change p • x.val = 0
    simpa only [pow_one] using ram.killed (x := x.val) (n := 1) x.property)

end MRScout.Digit
#print axioms MRScout.Digit.phase
#print axioms MRScout.Digit.first_level

