import MRField.Generator
import MRField.Release.ScoutLatAction
import MRField.Release.ScoutLatPrimary

/-!
# Dependence on the character after a change of lattice

A translation on primary points acts by the corresponding power of
one plus the parameter on the target. Hence changing the character
has no effect on the first digit, including at non-split places.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace QACorner
open MRField MRField.Orbit MRScout.Lattice
variable {M N G : Type} [AddCommGroup M] [AddCommGroup N] [Group G] [TopologicalSpace G]
    {p a l : ℕ} [Fact p.Prime] {E : AddMonoid.End N}
    (s : Scale (Primary.operator p (Orbit.delta p a M)) E l)
local notation "X" => AddCommGroup.primaryComponent (Points p a M) p
local notation "j" => AddSubgroup.subtype X
local notation "D" => Orbit.delta p a M
local notation "op" => Primary.operator p D
local notation "S" => shift (LastStep p a) M
local notation "c" => generator (p^(a+1))

theorem shift_out {x y : X} {n : ℕ} (h : y.val = S (c^n) x.val) :
    s.out y = ((E+1)^n) (s.out x) := by
  have step (z : X) : j ((op+1) z) = root p a M (j z) :=
    sub_add_cancel _ _
  have act : y = ((op+1)^n) x := by
    apply Subtype.ext
    change y.val = j (((op+1)^n) x)
    rw [h,map_pow,MRScout.Lattice.powers _ step]
    rfl
  have send (z : X) : s.out ((op+1) z) = (E+1) (s.out z) := by
    change s.out (op z + z) = E (s.out z) + s.out z
    rw [map_add,s.forward]
  exact (congrArg s.out act).trans (MRScout.Lattice.powers _ send n x)

theorem shift_first {x y : X} {t : Indices p a} (h : y.val = S t x.val)
    (hx : E (s.out x) = 0) : s.out y = s.out x := by
  obtain ⟨n,rfl⟩ := coordinates _ t
  rw [shift_out s h]
  clear h
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',end_mul,ih]
    exact (congrArg (· + s.out x) hx).trans (zero_add _)

variable {ρ : DiscreteAction G M} {φ ψ : G →* Indices p a}
    {hc : IsLocallyConstant φ} {hd : IsLocallyConstant ψ}
    {α β : DiscreteAction G N}
    (L : Carries s (Primary.action p (twist (LastStep p a) ρ φ hc)) α)
    (H : Carries s (Primary.action p (twist (LastStep p a) ρ ψ hd)) β)

include L H in
theorem first_independent (stable : β.stable E) (g : G) (y : level E 1) :
    α.act g y.val = β.act g y.val := by
  have ey : E y.val = 0 := by simpa only [pow_one] using (show (E^1) y.val = 0 from y.property)
  have fixed : E (β.act g y.val) = 0 :=
    (DFunLike.congr_fun (stable g).symm.eq y.val).trans
      ((congrArg (β.act g) ey).trans (map_zero _))
  obtain ⟨x,ex⟩ := s.onto y.val
  rw [← ex,← L.out,← H.out]
  apply shift_first s (t := ψ g * (φ g)⁻¹)
  · apply Subtype.ext
    funext i
    change ρ.act g (x.val.val ((φ g)⁻¹ * i)) =
      ρ.act g (x.val.val ((ψ g)⁻¹ * (ψ g * (φ g)⁻¹ * i)))
    rw [mul_assoc (ψ g),inv_mul_cancel_left]
  · rw [H.out,ex]
    exact fixed

include L in
theorem fixed_translation (g : G) {n b : ℕ} (e : c^n = (φ g)⁻¹)
    (fix : ∀ m : M, p^b • m = 0 → ρ.act g m = m)
    (x : X) (k : p^b • x.val = 0) :
    α.act g (s.out x) = ((E+1)^n) (s.out x) := by
  rw [← L.out]
  apply shift_out s
  apply Subtype.ext
  funext i
  change ρ.act g (x.val.val ((φ g)⁻¹ * i)) = x.val.val (c^n * i)
  rw [e]
  exact fix _ (congrFun (congrArg Subtype.val k) _)

end QACorner
#print axioms QACorner.shift_out
#print axioms QACorner.shift_first
#print axioms QACorner.first_independent
#print axioms QACorner.fixed_translation
