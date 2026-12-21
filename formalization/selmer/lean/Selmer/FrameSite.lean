import Selmer.FrameFamily
import Selmer.GeoFrame
import Selmer.WeilTowerSite

/-!
# Computing place data from the geometric points in an adapted frame

The coordinate map is required to intertwine the given matrix action.
A lift of an arbitrary residual basis need not preserve the form.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame
open Matrix Normalize Boundary ContinuousFibre KummerControl
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [StarRing k] [TrivialStar k]
  {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  {p m : ℕ} [NeZero p] (C : Cyclo.Data J k p) (hm : 0 < m)
  (a : Γ →* Matrix Two Two J) (ν : Γ →* Switches ι p) (d : Γ →* J)

open KummerPreimage
variable [Finite k] {S : Type*} {A : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)}
  (Q : FixedDiagram A N O (reduce a (C.fJ m)) ν)
  (G : Diagram A (action a C.ρ) N O)
  {E : Type} [AddCommGroup E] [Module C.order E] {geom : Γ →* AddMonoid.End E}
  (D : C.Geometric geom N Two) (e : (Two → J) ≃ₗ[J] D.T)
  (act : ∀ g x, e (a g *ᵥ x) = D.action g (e x))

abbrev ComputedSite (v : S) (l : ℕ) :=
  WeilTower.Site (D.frameAt_compatible e a act) (atLevel C a ν m) (atResidue C a)
    Q G (transition C hm a ν d (C.prime D.prime D.size))
    (C.digits (C.prime D.prime D.size)) hm v l

def zero_site (v : S) (base : Q.base.pos v = Positive.silent _ _)
    (res : G.pos v = Positive.silent _ _)
    (fixed : ∀ w, (∀ g, action a C.ρ (A.loc v g) w = w) → w = 0) :
    ComputedSite C hm a ν d Q G D e act v 0 :=
  WeilTower.Site.silent Q G (transition C hm a ν d (C.prime D.prime D.size))
    (D.frameAt_compatible e a act) (atLevel C a ν m) (atResidue C a)
    (C.digits (C.prime D.prime D.size)) hm v base res fixed

variable [IsDomain J] [CharZero J] [WfDvdMonoid J]
  (v : S) (P : LocalPoints (D.frameAt e a act) (A.loc v) (O v))
  [Finite (P.v.localTower.quotient 1)]

abbrev decomposition := (P.data (D.frameAt_compatible e a act)
  (C.digits (C.prime D.prime D.size))).decomposition D.complete C.uniformizer

set_option maxHeartbeats 3500000 in
def geometric_site (fixed : ∀ g, ν (A.loc v g) = 1)
    (s : WeilLocal.Data P.v.localTower (form J) (d.comp (A.loc v)))
    (base : Q.base.pos v = (decomposition C a D e act v P).positive
      (Tower.Place.localLevel (atLevel C a ν m) (A.loc v)))
    (res : G.pos v = (decomposition C a D e act v P).positive
      (Tower.Place.localLevel (atResidue C a) (A.loc v))) :
    ComputedSite C hm a ν d Q G D e act v (Fintype.card (decomposition C a D e act v P).U) :=
  WeilTower.Site.geometric (F := form J) (ψ := d) Q G (transition C hm a ν d (C.prime D.prime D.size))
    (D.frameAt_compatible e a act) (atLevel C a ν m) (atResidue C a)
    (C.digits (C.prime D.prime D.size)) hm
    ((C.ker m _).mpr (dvd_refl _)) (square C hm a ν)
    (C.switches_nil D.prime ι hm) (fun t => reduce_scalar C hm (C.fJ m t))
    (lift_pair (m := m) C a ν) (fun _ => rfl) D.complete C.uniformizer v fixed P s base res

end Selmer.SwitchRing.Frame

#print axioms Selmer.SwitchRing.Frame.geometric_site
#print axioms Selmer.SwitchRing.Frame.zero_site

