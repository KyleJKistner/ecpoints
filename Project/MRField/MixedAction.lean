import MRField.ProfileOptimum
import MRField.Retwist

/-!
# Universal rotation and specialization to an arbitrary character

The same finite list can be used for every formal character and every
collection of local restrictions.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 880000
namespace MRField.Isogeny
open MRField Orbit
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    (ρ : DiscreteAction G M) {p a l : ℕ} [hp : Fact p.Prime]
    {φ : G →* Indices p a} {hc : IsLocallyConstant φ}

scoped instance coordTopo (p a : ℕ) : TopologicalSpace (Indices p a) := ⊥
scoped instance coordDiscrete (p a : ℕ) : DiscreteTopology (Indices p a) := ⟨rfl⟩

def inflate (C : Type) [Group C] [TopologicalSpace C] : DiscreteAction (G × C) M where
  act := ρ.act.comp (MonoidHom.fst _ _)
  lc x := (ρ.lc x).comp_continuous continuous_fst

def mixed (p a : ℕ) [Fact p.Prime] : DiscreteAction (G × Indices p a) (Points p a M) :=
  twist (LastStep p a) (inflate ρ (Indices p a)) (MonoidHom.snd _ _)
    ((IsLocallyConstant.iff_continuous _).mpr continuous_snd)

theorem mix_stable (p a : ℕ) [Fact p.Prime] : (mixed ρ p a).stable (delta p a M) :=
  (ramified p a _ _ _).stable

abbrev Family (p a l : ℕ) [Fact p.Prime] := Kernel (mixed ρ p a) (delta p a M) l

variable {ρ} (N : Family ρ p a l)

def specialize (φ : G →* Indices p a) (hc : IsLocallyConstant φ) :
    Kernel (twist (LastStep p a) ρ φ hc) (delta p a M) l where
  C := N.C
  step := N.step
  killed := N.killed
  stable g := N.stable (g,φ g)

theorem specialize_act (φ : G →* Indices p a) (hc : IsLocallyConstant φ) (g : G)
    (x : N.Space) : (specialize N φ hc).action.act g x = N.action.act (g,φ g) x := rfl

theorem specialize_fixed (φ : G →* Indices p a) (hc : IsLocallyConstant φ)
    (U : Set G) (b : ℕ) : counts (specialize N φ hc) b U =
      counts N b ((fun g => (g,φ g)) '' U) := by
  have e : fixedBy (specialize N φ hc) b U = fixedBy N b ((fun g => (g,φ g)) '' U) := by
    ext x
    constructor
    · rintro h _ ⟨g,hg,rfl⟩
      exact h g hg
    exact fun h g hg => h _ ⟨_,hg,rfl⟩
  exact congrArg (fun W : Set (level N.parameter b) => Nat.card W) e

theorem specialize_same (φ ψ : G →* Indices p a)
    (hc : IsLocallyConstant φ) (ht : IsLocallyConstant ψ)
    {x : N.Space} (hx : N.parameter x = 0) (g : G) :
    (specialize N ψ ht).action.act g x = (specialize N φ hc).action.act g x :=
  (specialize N φ hc).same_action ψ ht g hx

def universal (K : Kernel (twist (LastStep p a) ρ φ hc) (delta p a M) l) :
    Family ρ p a l where
  C := K.C
  killed := K.killed
  step := K.step
  stable g := by
    intro x hx
    have h : (mixed ρ p a).act g x =
        (twist (LastStep p a) ρ φ hc).act g.1
          (shift (LastStep p a) M (g.2⁻¹ * φ g.1) x) := by
      apply Subtype.ext
      funext i
      change ρ.act g.1 (x.val (g.2⁻¹ * i)) = ρ.act g.1
        (x.val (g.2⁻¹ * φ g.1 * ((φ g.1)⁻¹ * i)))
      rw [mul_assoc,mul_inv_cancel_left]
    change (mixed ρ p a).act g x ∈ K.C
    rw [h]
    exact K.stable _ (K.rot_mem _ hx)

end MRField.Isogeny
#print axioms MRField.Isogeny.specialize_same
#print axioms MRField.Isogeny.universal
