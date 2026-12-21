import Bridge.HaarFiniteJetObserved
import Bridge.HaarFiniteJetOldImage

/-!
# From isolated old inertia elements to scalar stability

The input at each earlier position is a single element acting trivially
on the residual plane and nontrivially on exactly that residue character.
No normalization of the nonzero residue value is imposed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6800
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open Selmer Selmer.SwitchRing ResidualRows Matrix
open scoped Classical

variable {k : Type} {R B G Λ Γ I J d V T : Type*}
  [Field k] [CommRing R] [Algebra k R] [StarRing R] [StarRing k]
  [Group G] [Group Λ] [Group Γ] [AddCommGroup V] [Module k V]
  {L : Λ →* Module.End k V} (e : V ≃ₗ[k] k × k)
  (obs : Λ →* Multiplicative (T → k))

def IsolatedValues (L : Λ →* Module.End k V) (obs : Λ →* Multiplicative (T → k)) : Prop :=
  ∀ i, ∃ g, L g = 1 ∧ (obs g).toAdd i ≠ 0 ∧ ∀ j, j ≠ i → (obs g).toAdd j = 0

omit [StarRing k] in
theorem planeAction_one {g : Λ} (h : L g = 1) : planeAction e L g = 1 := by
  apply LinearMap.ext
  intro v
  obtain ⟨v, rfl⟩ := e.surjective v
  rw [planeAction_apply, h, Module.End.one_apply, Module.End.one_apply]

variable [Fintype J] [Fintype T] [CommRing B] [Fintype I] [DecidableEq I]
  {n : ℕ} [NeZero n] {ν : G →* Selmer.SwitchRing.Switches J n}
  (D : JetTest k R d ν) (u : T ↪ J) (x : T → R)
  (active : ∀ i, (D.t (u i)).fst = x i)
  (absent : ∀ j ∉ Set.range u, (D.t j).fst = 0)
  (gen : ∀ b : T → k, (∀ i, b i ≠ 0) →
    Subring.closure (Set.range fun i => 1 + algebraMap k R (b i) * x i) = ⊤)
  {f : Translation.Form R (I → R)} {c : Frobenius.Cochain f Γ d}
  {f₀ : Translation.Form k V} {π : Λ →* Γ} (red : JetReduction c π f₀ L)
  (r : G →* Λ) (onto : Function.Surjective r)
  (read : ∀ g i, (obs (r g)).toAdd i = ((ν g).toAdd (u i)).val)
  (a : G →* Matrix I I B) (ρ : B →+* k)
  (base : ∀ g x, c.L (π (r g)) x =
    («prefix» D.t D.sq D.order (ν g)).fst • ((a g).map ((algebraMap k R).comp ρ) *ᵥ x))

/-- The `base` premise is exactly the twist identity of `SwitchAny`. -/
def inertia_of_positions (isolated : IsolatedValues L obs) :
    InertiaActions (planeAction e L) obs π c := by
  choose g hg hn hi using isolated
  let b : T → k := fun i => (obs (g i)).toAdd i
  refine ⟨?_, Set.range (fun i => 1 + algebraMap k R (b i) * x i), gen b hn, ?_⟩
  · intro y
    have hA : planeAction e L y.val = 1 :=
      LinearMap.ext (jointKernel_action (planeAction e L) obs y)
    have ho := jointKernel_observation (planeAction e L) obs y
    obtain ⟨w, hw⟩ := onto y.val
    rw [← hw] at hA ho ⊢
    apply LinearMap.ext
    intro z
    rw [scalar_on_kernel D red e r a ρ base w hA,
      oldScalar_trivial D u x active absent r obs read w ho, one_smul, Module.End.one_apply]
  · rintro _ ⟨i, rfl⟩
    obtain ⟨w, hw⟩ := onto (g i)
    have hA := planeAction_one e (hg i)
    have ho := hi i
    rw [← hw] at hA ho
    refine ⟨g i, ?_⟩
    intro z
    rw [← hw, scalar_on_kernel D red e r a ρ base w hA,
      oldScalar_isolated D u x active absent r obs read w i ho, hw]

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.planeAction_one
#print axioms ECPoints.Conductor.HaarFinite.inertia_of_positions
