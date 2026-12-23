import MRField.Release.QACornerShift

/-!
# Keeping the same lattice when the character changes

The two actions differ by a power of one plus the parameter. Stability
of the kernel and equivariance of the return map therefore pass to
any other character. Both lifts give the same action after reduction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace QACorner.Retwist
open MRField MRField.Orbit MRScout.Lattice
variable {M N W G : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup W]
    [Group G] [TopologicalSpace G] {p a l b : ℕ} [Fact p.Prime]
    {E : AddMonoid.End N} {F : AddMonoid.End W}
    {s : Scale (Primary.operator p (Orbit.delta p a M)) E l}
    {ρ : DiscreteAction G M} {φ : G →* Indices p a} {hc : IsLocallyConstant φ}
    {α : DiscreteAction G N} {β : DiscreteAction G W}
    (L : Carries s (Primary.action p (twist (LastStep p a) ρ φ hc)) α)
    (ψ : G →* Indices p a) (hd : IsLocallyConstant ψ)
local notation "X" => AddCommGroup.primaryComponent (Points p a M) p
local notation "op" => Primary.operator p (Orbit.delta p a M)
local notation "old" => Primary.action p (twist (LastStep p a) ρ φ hc)
local notation "new" => Primary.action p (twist (LastStep p a) ρ ψ hd)

def sameScale (D : AddMonoid.End M) : Scale D D 0 where
  out := AddMonoidHom.id _
  back := AddMonoidHom.id _
  onto := Function.surjective_id
  forward _ := rfl
  reverse _ := rfl
  turn _ := by rw [pow_zero]; rfl

theorem translation (g : G) {n : ℕ} (e : generator (p^(a+1)) ^ n = φ g * (ψ g)⁻¹)
    (x : X) : (new).act g x = ((op+1)^n) ((old).act g x) := by
  apply shift_out (sameScale op)
  apply Subtype.ext
  funext i
  change ρ.act g (x.val.val ((ψ g)⁻¹ * i)) =
    ρ.act g (x.val.val ((φ g)⁻¹ * (generator (p^(a+1)) ^ n * i)))
  rw [e,mul_assoc (φ g),inv_mul_cancel_left]

include L in
theorem out (g : G) {n : ℕ} (e : generator (p^(a+1)) ^ n = φ g * (ψ g)⁻¹)
    (x : X) : s.out ((new).act g x) = ((E+1)^n) (α.act g (s.out x)) := by
  have step (z : X) : s.out ((op+1) z) = (E+1) (s.out z) :=
    (map_add s.out (op z) z).trans (congrArg (· + s.out z) (s.forward z))
  rw [translation (hc := hc) ψ hd g e,MRScout.Lattice.powers _ step,L.out]

include L in
theorem preserves : s.Preserves new := by
  intro g x h
  obtain ⟨n,e⟩ := coordinates _ (φ g * (ψ g)⁻¹)
  change s.out x = 0 at h
  change s.out ((new).act g x) = 0
  rw [out L ψ hd g e,h,map_zero,map_zero]

def action := s.action new (preserves L ψ hd)

theorem carries : Carries s new (action L ψ hd) := by
  apply s.carries
  intro g x
  obtain ⟨n,e⟩ := coordinates _ (φ g * (ψ g)⁻¹)
  have step (z : N) : s.back ((E+1) z) = (op+1) (s.back z) :=
    (map_add s.back (E z) z).trans (congrArg (· + s.back z) (s.reverse z))
  rw [out L ψ hd g e,MRScout.Lattice.powers _ step,L.back,translation (hc := hc) ψ hd g e]

variable {t : Scale E F b} (H : Carries t α β)

include H in
theorem residual_lift (stable : β.stable F) (g : G) (y : N)
    (k : (F^1) (t.out y) = 0) :
    t.out ((action L ψ hd).act g y) = β.act g (t.out y) := by
  let h := carries (L.comp H) ψ hd
  have eq := first_independent _ h (L.comp H) stable g ⟨t.out y,k⟩
  obtain ⟨x,rfl⟩ := s.onto y
  rw [← (carries L ψ hd).out]
  exact (h.out g x).trans eq

end QACorner.Retwist
#print axioms QACorner.Retwist.translation
#print axioms QACorner.Retwist.out
#print axioms QACorner.Retwist.carries
#print axioms QACorner.Retwist.residual_lift
