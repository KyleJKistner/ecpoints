import Bridge.PowerFormula
import Selmer.TowerScalars

/-!
# Lifting tower values to the p-power torsion

A compatible π-division tower on primitive tuples yields additive
columns at finite precision. No basis of torsion over the truncated
ring is chosen.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5200
namespace ECPoints.Global.PrimitivePair
open ECPoints.RelativeTwist ECPoints.PrimePowerSwitch
open ECPoints.PadicChart Function
open scoped Fin.CommRing Classical

variable {p q N : ℕ} [NeZero N] [NeZero q] (h : N = q*p)
  {A : Type} [AddCommGroup A]
local notation "M" => Tuples (kernel h) A
local notation "T" => translate (A := A) (kernel h) 1
local notation "R" => translate (A := A) (kernel h) 1 ^ q

open ECPoints.PadicChart.TupleLevel (tor killed)
variable (m : ℕ)
local notation "n" => p^(m+1)
local notation "Aₙ" => tor A (p^(m+1))
local notation "V" => Tuples (kernel h) (tor A (p^(m+1)))

open Selmer KummerPreimage Selmer.SwitchRing.Frame
variable {J k : Type} [CommRing J] [StarRing J] [Field k] (C : Cyclo.Data J k N)

open Filter
variable {G : Type} [Group G] {D : G →* Module.End J (Two → J)}
  {O : G → Filter G} {U : G →* AddMonoid.End (Tuples (kernel h) A)}
  (W : Tower C.π D O U) (φ : W.φ = pi h)

include φ in
lemma lift_exists (x : Two → J) : ∃ z : V, up h m z = W.t m x := by
  apply up_of_killed
  rw [← H_pi,← φ,W.killed,map_zero]

def values : (Two → J) →+ (V) := AddMonoidHom.mk'
  (fun x => (lift_exists h m C W φ x).choose) (by
    intro x y
    apply up_inj h m
    rw [map_add (up h m),(lift_exists h m C W φ _).choose_spec,(lift_exists h m C W φ _).choose_spec,
      (lift_exists h m C W φ _).choose_spec,map_add])

lemma up_values (x : Two → J) : up h m (values h m C W φ x) = W.t m x :=
  (lift_exists h m C W φ _).choose_spec

def ofTower (compat : W.Compatible) (digits : Digits C.π)
    (div : ∀ y : M, ∃ z, p • z = y)
    (X : Two → Aₙ) (start : ∀ i, up h m (H h m (col h (X i))) = W.t m (Pi.single i 1)) :
    Columns h A m C where
  digits := digits
  div := div
  τ := values h m C W φ
  vanish x := up_inj h m (by rw [up_values,map_zero]; exact (W.kernel m _).mpr ⟨x,rfl⟩)
  root x := by
    apply up_inj h m
    have eu : C.u • x = C.π • x + x := by rw [Cyclo.Data.π,sub_smul,one_smul,sub_add_cancel]
    rw [up_values,up_shift,up_values,eu,map_add,compat,φ]
    exact sub_add_cancel _ _
  killed x := by rw [up_values,← φ,W.killed]
  X := X
  column i := up_inj h m (by rw [up_values,start])

end ECPoints.Global.PrimitivePair

#print axioms ECPoints.Global.PrimitivePair.ofTower
