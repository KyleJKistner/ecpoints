import Selmer.TowerChoice
/-!
# A complete baseline from a single global division tower

Vanishing at the changing sites is already forced by the zero positive
complex and the local comparison at the residual level.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Boundary ContinuousFibre ResidualRows Normalize Duality Matrix

variable {R k Γ S W I ι : Type*}
  [CommRing R] [StarRing R] [Finite R] [Field k] [StarRing k] [TrivialStar k] [Finite k]
  [Group Γ] [Fintype S] [AddCommGroup W] [Module k W]
  [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] 
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {p : ℕ} [NeZero p] {a : Γ →* Matrix I I R} {ν : Γ →* Switches ι p}
  {Q : FixedDiagram A N O a ν} {L₀ : Γ →* Module.End k W}
  {G : Diagram A L₀ N O}
  {f : Translation.Form (GroupRing R (Switches ι p)) (I → GroupRing R (Switches ι p))}
  {f₀ : Translation.Form k W} {χ : Γ →* GroupRing R (Switches ι p)}
  {χ₀ : Γ →* k} {redV : (I → GroupRing R (Switches ι p)) →+ W}
  {red : Chart.Transition redV f χ f₀ χ₀ (universal a ν) L₀}
  {charts : Chart.Family redV (RingHom.ker red.ρ) f χ f₀ χ₀ Q.source G}

omit [Finite R] [Finite k] [TrivialStar k] [Fintype S] in
theorem silent_fixed (C : Chart.Family redV (RingHom.ker red.ρ) f χ f₀ χ₀ Q.source G)
    (v : S) (sil : (Q.base.pos v) = Positive.silent _ _)
    (w : W) (h : ∀ g, L₀ (A.loc v g) w = w) : w = 0 := by
  have hw := (C v).compare.zero w (by funext g; exact sub_eq_zero.mpr (h g))
  obtain ⟨x,hx,rfl⟩ := (C v).low.lift w hw
  have sub : (Q.source.pos v).u0 ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    have hy : y.val = 0 := by
      have zero : ∀ z ∈ (Q.base.pos v).u0, z = 0 := by rw [sil]; exact fun _ h => h
      exact zero _ y.property
    change embed (Switches ι p) y.val = 0
    rw [hy,map_zero]
  rw [show x = 0 from sub hx,map_zero]

open KummerControl KummerPreimage KummerPreimage.Tower
variable {J U E : Type} [CommRing J] [AddCommGroup U] [Module J U] [AddCommGroup E]
  {π : J} {m : ℕ} {Jact : Γ →* Module.End J U} {geom : Γ →* AddMonoid.End E}
  {Z : Tower π Jact N geom} (c : Z.Compatible)
  (B : Level π m Jact (specialized a ν 1)) (B₀ : Level π 1 Jact L₀)

def geometricLayers : Layers a ν L₀ N π m B.ρ (primaryGroup c) where
  action := primaryAction c
  seq := torsionSequence c B
  orbits := primary_orbits c
  primary := primary c
  i := (torsionSequence c B₀).i
  inj := (torsionSequence c B₀).injective
  act := (torsionSequence c B₀).equivariant
  tors y := by simpa only [pow_one] using (torsionSequence c B₀).exactness y

variable [Finite W] [Nontrivial W]

structure GeometricPlaces (Q : FixedDiagram A N O a ν) (digits : Digits π) (hm : 0 < m) where
  retained : ∀ v, (∀ g, ν (A.loc v g) = 1) →
    Submodule J (FibreSubgroup.H1 ((primaryAction c).comp (A.loc v)) (O v))
  choice : ∀ v h, AtTower c B B₀ (A.loc v) (O v) digits hm (Q.base.local_mul v)
    (Q.base.pos v) (retained v h)

def GeometricPlaces.baseline {digits : Digits π} {hm : 0 < m}
    (P : GeometricPlaces c B B₀ Q digits hm)
    (C : Chart.Family redV (RingHom.ker red.ρ) f χ f₀ χ₀ Q.source G) :
    Baseline Q (geometricLayers c B B₀) where
  retained := P.retained
  check v h := (P.choice v h).rule
  silent v h := silent_fixed C v (Q.silent v h)

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.geometricLayers
#print axioms Selmer.SwitchRing.GeometricPlaces.baseline
