import Selmer.FrameFixed

/-!
# Reduction of a signed baseline on a geometric Tate lattice

At the first level the root-of-unity factor disappears, and the two
columns give the original coordinates on the first kernel. This identifies
the residual action for every baseline character and coefficient map.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700

namespace ECPoints.Global.Transport
open Function Filter Module
open Selmer Primitive Bar Boundary ContinuousFibre ResidualRows

open Matrix Selmer.KummerPreimage Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic

variable {J k : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
    {p : ℕ} [NeZero p] (C : Cyclo.Data J k p)
    {Γ R E : Type*} [Group Γ] [CommRing R] [AddCommGroup E]
    {ρ : R →+* k} {H : Γ →* AddMonoid.End E} {N : Γ → Filter Γ}
    (D : TateData p ρ H N) (f : R →+* J) (χ : Additive Γ →+ Fin p)
local notation "B" => baseline C χ (baseMatrices D.action D.basis f)

theorem reduction (g : Γ) :
    reduce (B) C.ρ g = (actionColumns D.action D.basis g).map ρ := by
  apply Matrix.ext
  intro i j
  change C.ρ (C.u ^ (-(χ (Additive.ofMul g))).val * f (actionColumns D.action D.basis g i j)) =
    ρ (actionColumns D.action D.basis g i j)
  rw [map_mul,map_pow,C.u_one,one_pow,one_mul,D.residue_f C f]

theorem lifted (g : Γ) (x : Two → R) :
    action (B) C.ρ g (ρ ∘ x) = ρ ∘ D.basis.symm (D.action g (D.basis x)) := by
  change (1 : k) • (reduce (B) C.ρ g *ᵥ (ρ ∘ x)) = _
  rw [reduction,one_smul,← actionColumns_apply]
  exact funext (fun i => (ρ.map_mulVec _ x i).symm)

theorem first (g : Γ) (x : Two → k) :
    (D.first (action (B) C.ρ g x)).val = H g (D.first x).val := by
  choose y hy using fun i => D.onto (x i)
  have e : ρ ∘ y = x := funext hy
  rw [← e,lifted,← D.first_all,D.basis.apply_symm_apply,D.tower.act,D.first_all]


theorem action_eq {μ : Γ →* Module.End k (Two → k)}
    (acts : ∀ g x, H g (D.first x).val = (D.first (μ g x)).val) :
    action (B) C.ρ = μ := by
  refine MonoidHom.ext fun g => LinearMap.ext fun x => D.first.injective (Subtype.ext ?_)
  exact (first C D f χ g x).trans (acts g x)

end ECPoints.Global.Transport

#print axioms ECPoints.Global.Transport.action_eq
