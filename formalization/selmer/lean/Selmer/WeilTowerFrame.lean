import Selmer.FrameSite
import Selmer.WeilTowerSeparated

/-!
# Ordinary geometric sites in the two-dimensional Tate frame

The frame determines both transitions and the residual adjoint. One
decomposition element separating the residual characters forces
isotropy over the full group algebra. No finite formal basis or separate
comparison of ordinary submodules is required.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame
open Matrix Normalize Boundary ContinuousFibre KummerControl KummerPreimage
open ArithDual ScalarRealization ResidualRows Module

variable {J k : Type} [CommRing J] [StarRing J] [Field k] [StarRing k] [TrivialStar k]
  {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  {p m : ℕ} [NeZero p] (C : Cyclo.Data J k p) (hm : 0 < m)
  (a : Γ →* Matrix Two Two J) (ν : Γ →* Switches ι p) (d : Γ →* J)
  [Finite k] {S : Type*} {A : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)}
  (Q : FixedDiagram A N O (reduce a (C.fJ m)) ν)
  (G : Diagram A (action a C.ρ) N O)
  {E : Type} [AddCommGroup E] [Module C.order E] {geom : Γ →* AddMonoid.End E}
  (D : C.Geometric geom N Two) (e : (Two → J) ≃ₗ[J] D.T)
  (act : ∀ g x, e (a g *ᵥ x) = D.action g (e x))
  (v : S) (P : LocalPoints (D.frameAt e a act) (A.loc v) (O v))

set_option maxHeartbeats 900000 in
def wild_site (ha : HasDet a d) (fixed : ∀ g, ν (A.loc v g) = 1)
    {T : Type} [AddCommGroup T] {H : Subgroup (A.D v)} [H.Normal]
    {U : Submodule J (Tower.primaryGroup (D.frameAt_compatible e a act))}
    (F : Wild.Reduction
      (P.division (D.frameAt_compatible e a act) (atLevel C a ν m)
        (C.digits (C.prime D.prime D.size)) hm) H T U)
    (comp : Wild.Compact (O v)) (lat : Wild.LatticeAt p (rational P.U))
    (cyc : (P.v.localTower.φ + 1) ^ p = 1)
    (nz : ∃ y, F.σ y = 0 ∧ y ≠ 0)
    (base : Q.base.pos v = F.positive
      ((Tower.torsionSequence (D.frameAt_compatible e a act) (atLevel C a ν m)).restrict (A.loc v))
      (C.onto m) (Q.base.local_mul v))
    (res : G.pos v = F.positive (P.residual (D.frameAt_compatible e a act)
      (atLevel C a ν m) (atResidue C a) (C.digits (C.prime D.prime D.size)) hm)
      C.surj (Q.base.local_mul v))
    (sep : WeilTower.Separated ((action a C.ρ).comp (A.loc v)) ((smallChar C d).comp (A.loc v)))
    (K : Conditions ((smallChar C d).comp (A.loc v)) (O v)) (I : K.H2 →ₗ[k] k)
    (hi : Function.Injective I)
    (dual : Function.Injective (localCup (G.action v) K (f := form k)
      (fun g => small_sim C hm ν (C.prime D.prime D.size) ha (A.loc v g))))
    (ambient : finrank k (HAt A (action a C.ρ) O v) = 2)
    (line : WeilTower.Euler (G.pos v)) :
    ComputedSite C hm a ν d Q G D e act v 1 := by
  let c := D.frameAt_compatible e a act
  let prime := C.prime D.prime D.size
  let t := transition C hm a ν d prime
  have units : ∀ r, t.ρ r ≠ 0 → IsUnit r :=
    SwitchRing.unit D.prime switches_p_group C.char (C.residue_onto hm) (C.nilpotent hm)
  have plane : finrank k (Two → k) = 2 := by rw [finrank_pi,Fintype.card_fin]
  have alt : ∀ w, (form k).pair w w = 0 := fun w => by
    change w 0 * star (w 1) - w 1 * star (w 0) = 0
    rw [star_trivial,star_trivial,mul_comm,sub_self]
  exact WeilTower.Site.separated Q G t c (atLevel C a ν m) (atResidue C a)
    (C.digits prime) hm (square C hm a ν) units
    (fun x => ((QuotientKernel.vector (ι := Two) (surj (ι := ι) C hm)).kernel x).mp)
    v fixed P F comp D.prime lat cyc nz base res
    (residue_star (G := Switches ι p) (C.residue_star prime hm))
    (sim C ν ha m) sep plane alt
    (small_sim C hm ν prime ha) K I hi dual ambient line

end Selmer.SwitchRing.Frame

#print axioms Selmer.SwitchRing.Frame.wild_site
