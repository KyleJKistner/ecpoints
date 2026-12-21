import Bridge.HaarFiniteJetBaseline
import Bridge.HaarFiniteJetOrigin

/-!
# Old local data before choosing the new site

The residual tests are only imposed on the old inertia and Frobenius
elements. A separate one-element test treats the initial mark.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6800
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open Selmer Boundary Frobenius OldPrimes KummerAction ResidualRows ActionSwitch

variable {k : Type} {d : ℕ} {R Γ Λ S W V F : Type*}
  [Field k] [CommRing R] [StarRing R] [Algebra k R] [StarRing k]
  [Group Γ] [Group Λ] [Field F] [AddCommGroup W] [Module R W]
  [AddCommGroup V] [Module k V] [Finite W]
  {f : Translation.Form R W} {c : Cochain f Γ (Fin d)}
  {A : Sites Γ S} {N : Λ → Filter Λ} {X : Sources k A N}
  {f₀ : Translation.Form k V} {L₀ : Λ →* Module.End k V}
  (red : JetReduction c X.π f₀ L₀)
  {I G : Type*} [Group G] {n : ℕ} [NeZero n] {ν : G →* SwitchRing.Switches I n}
  (J : JetTest k R (Fin d) ν)

include J red in
theorem baseline_silent {g : Λ} (cyclo : c.χ (X.π g) = 1)
    (fixed : ∀ x, L₀ g x = x → x = 0) : c.Silent (X.π g) :=
  c.silent_of_residue cyclo (J.nil red.ρ) red.p red.surj red.kernel
    (L₀ g).toAddMonoidHom (red.act g) fixed

variable {D : Roots k F} {L : Γ →* (F →+* F)} {old : Finset S}
  (P : KummerAction.Family D L A old)
  (eqχ : c.χ = D.cyclo L (algebraMap k R))

include J red P eqχ in
theorem old_sites_data (normal : ∀ v : old, (A.inertia v).Normal)
    (inert : ∀ v : old, ∀ g ∈ (X.source v).inertia, L₀ (X.loc v g) = 1)
    (fixed : ∀ v : old, ∀ x, L₀ (X.loc v (X.source v).fr) x = x → x = 0) :
    OldData A old c (fun v => c.primitive (A.σ v)) := by
  refine P.old_data_of_residue (algebraMap k R) c eqχ normal (J.nil red.ρ)
    red.p red.surj red.kernel ?_ (fun v => (L₀ (X.loc v (X.source v).fr)).toAddMonoidHom)
    ?_ fixed
  · intro v a ha w
    rw [← (X.source v).image] at ha
    obtain ⟨g, hg, rfl⟩ := ha
    rw [← X.square, red.act, inert v g hg, Module.End.one_apply]
  · intro v w
    have hs : X.π (X.loc v (X.source v).fr) = A.σ v :=
      (X.square v (X.source v).fr).trans (congrArg (A.loc v) (X.source v).frob)
    rw [← hs]
    exact red.act _ w

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.baseline_silent
#print axioms ECPoints.Conductor.HaarFinite.old_sites_data
