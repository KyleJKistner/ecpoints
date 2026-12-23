import MRField.Release.ScoutLatAction

/-!
# Local boundary pairs through a projection and a radical quotient

Both lifts are of points, so the pulled-back cochains are actual
coboundaries in the original divisible module.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200
namespace MRScout.Lattice
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G]
  {ρ σ : DiscreteAction G M} {α β : DiscreteAction G N} {γ : DiscreteAction G W}
  {L : Scale D E l} {R : Scale D E t} {P : Family D Z} {s : G → Z → Z}
open MRScout.Reduction
variable {U : Type} [CommGroup U] {J : Family D (Additive U)}
    {w : G → U → U} {χ : G → Additive U → Additive U}

def Vanishes (P : Family D (Additive U)) (ρ σ : DiscreteAction G M) (w : G → U → U) : Prop :=
  ∀ (r : ℕ) (x y : M),
    (∀ g, (D^r) (ρ.boundary x g) = 0) → (∀ g, (D^r) (σ.boundary y g) = 0) →
    ∃ z : G → U, IsLocallyConstant z ∧ ∀ g u, z g * w g (z u) / z (g*u) =
      (P.b r (ρ.boundary x g) (σ.act g (σ.boundary y u))).toMul

theorem Vanishes.pullback (h : Vanishes J ρ σ w)
    (a : Carries L ρ α) (b : Carries R σ β) :
    Vanishes (pull J L R) α β w := by
  intro n x y hx hy
  obtain ⟨z,lc,eq⟩ := h n (L.back x) (R.back y)
    (fun g => by rw [← a.back_boundary];exact L.upper (hx g))
    (fun g => by rw [← b.back_boundary];exact R.upper (hy g))
  refine ⟨z,lc,fun g u => ?_⟩
  change _ = (J.b n (L.back (α.boundary x g)) (R.back (β.act g (β.boundary y u)))).toMul
  rw [a.back_boundary,b.back,b.back_boundary]
  exact eq g u

variable (cov : Pass.Law J ρ σ χ) (bd : Bounded J c)
local notation "Y" => Target J c
local notation "H" => parameter J c
local notation "τ" => Pass.act c cov

theorem Vanishes.primitive (h : Vanishes J ρ σ w)
    {x : G → M} {y : G → Y} (xa : ∃ t, ρ.boundary t = x) (yb : ∃ t, (τ).boundary t = y)
    (hx : ∀ g, (D ^ r) (x g) = 0) (hy : ∀ g, (H ^ r) (y g) = 0) :
    ∃ z : G → U, IsLocallyConstant z ∧ ∀ g u, z g * w g (z u) / z (g*u) =
      (Descend.value (quotient J c bd) r (x g) ((τ).act g (y u))).toMul := by
  let f := quotient J c bd
  obtain ⟨a₀,rfl⟩ := xa
  obtain ⟨b₀,rfl⟩ := yb
  obtain ⟨v,hv⟩ := level.surj D c J.onto a₀
  obtain ⟨t,ht⟩ := f.onto b₀
  let X := ρ.boundary v
  let B := σ.boundary t
  have ex (g : G) : (D^c) (X g) = ρ.boundary a₀ g :=
    (ρ.boundary_map (cov.left.pow c) v g).symm.trans (by rw [hv])
  have ey (g : G) : f.q (B g) = (τ).boundary b₀ g :=
    (Pass.boundary c cov g t).symm.trans (by rw [← ht];rfl)
  have kx (g : G) : (D^(r+c)) (X g) = 0 := Descend.lifted (hx g) (ex g)
  have ky (g : G) : (D^(r+c)) (B g) = 0 := high f (by rw [ey];exact hy g)
  obtain ⟨z,lc,eq⟩ := h (r+c) v t kx ky
  refine ⟨z,lc,fun g u => ?_⟩
  have ea : f.q (σ.act g (B u)) = (τ).act g ((τ).boundary b₀ u) :=
    congrArg ((τ).act g) (ey u)
  have k := Pass.levelled (Pass.stable c cov) g (hy u)
  exact (eq g u).trans (congrArg Additive.toMul
    (Descend.evaluate f _ _ (hx g) k (X g) _ (ex g) ea).symm)

end MRScout.Lattice
#print axioms MRScout.Lattice.Vanishes.pullback
#print axioms MRScout.Lattice.Vanishes.primitive
