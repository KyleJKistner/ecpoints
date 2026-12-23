import MRField.MixedAction

/-!
# An arbitrary phase has the neutral action on the first level

Apply the existing retwisting result to the product group, once,
with its second projection and the trivial character. A label at
a single element need not extend to a homomorphism.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6300
namespace MRScout.Residual.Transport
open MRField Isogeny Orbit
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {p a l : ℕ} [hp : Fact p.Prime]
    (N : Family ρ p a l)

theorem any_label (g : G) (i : Indices p a) {x : N.Space} (hx : N.parameter x = 0) :
    N.action.act (g,i) x = N.action.act (g,1) x := by
  let φ : G × Indices p a →* Indices p a := MonoidHom.snd _ _
  have hc : IsLocallyConstant φ :=
    (IsLocallyConstant.iff_continuous _).mpr continuous_snd
  let T : Kernel (twist (LastStep p a) (inflate ρ (Indices p a)) φ hc)
      (delta p a M) l := N
  have e := T.same_action 1 (IsLocallyConstant.const 1) (g,i) hx
  exact e.symm

end MRScout.Residual.Transport
#print axioms MRScout.Residual.Transport.any_label
