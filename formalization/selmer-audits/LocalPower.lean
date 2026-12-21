import PowerNorm

/-!
# Constructing local witnesses in the same frame

This is the prime-power form of the two constructors in FrameSite.
Local points and pairing comparisons are still arithmetic hypotheses.
-/
set_option autoImplicit false
noncomputable section
namespace ECPoints.PrimePowerSwitch
open Selmer Selmer.SwitchRing Selmer.SwitchRing.Frame
open Matrix Normalize Boundary ContinuousFibre KummerControl
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [StarRing k] [TrivialStar k]
  {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  {p exp nS m : ℕ} [NeZero nS] [IsDomain J] (C : Cyclo.Data J k nS) (hm : 0 < m)
  (a : Γ →* Matrix Two Two J) (ν : Γ →* Switches ι nS) (d : Γ →* J)

open KummerPreimage
variable [Finite k] {S : Type*} {A : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)}
  (Q : FixedDiagram A N O (reduce a (C.fJ m)) ν)
  (G : Diagram A (action a C.ρ) N O)
  {E : Type} [AddCommGroup E] [Module C.order E] {geom : Γ →* AddMonoid.End E}
  (D : Points C p exp geom N) (e : (Two → J) ≃ₗ[J] D.T)
  (act : ∀ g x, e (a g *ᵥ x) = D.action g (e x))

abbrev PowerSite (v : S) (l : ℕ) :=
  WeilTower.Site (D.frameAt_compatible e a act) (atLevel C a ν m) (atResidue C a)
    Q G (transition C hm a ν d (digits_surjective C D.prime D.order D.size))
    (C.digits (digits_surjective C D.prime D.order D.size)) hm v l

def zero_site (v : S) (base : Q.base.pos v = Positive.silent _ _)
    (res : G.pos v = Positive.silent _ _)
    (fixed : ∀ w, (∀ g, action a C.ρ (A.loc v g) w = w) → w = 0) :
    PowerSite C hm a ν d Q G D e act v 0 :=
  WeilTower.Site.silent Q G (transition C hm a ν d (digits_surjective C D.prime D.order D.size))
    (D.frameAt_compatible e a act) (atLevel C a ν m) (atResidue C a)
    (C.digits (digits_surjective C D.prime D.order D.size)) hm v base res fixed

variable [CharZero J] [WfDvdMonoid J]
  (v : S) (P : LocalPoints (D.frameAt e a act) (A.loc v) (O v))
  [Finite (P.v.localTower.quotient 1)]

abbrev decomposition := (P.data (D.frameAt_compatible e a act)
  (C.digits (digits_surjective C D.prime D.order D.size))).decomposition D.complete C.uniformizer

set_option maxHeartbeats 3500000 in
def geometric_site (fixed : ∀ g, ν (A.loc v g) = 1)
    (s : WeilLocal.Data P.v.localTower (form J) (d.comp (A.loc v)))
    (base : Q.base.pos v = (decomposition C a D e act v P).positive
      (Tower.Place.localLevel (atLevel C a ν m) (A.loc v)))
    (res : G.pos v = (decomposition C a D e act v P).positive
      (Tower.Place.localLevel (atResidue C a) (A.loc v))) :
    PowerSite C hm a ν d Q G D e act v (Fintype.card (decomposition C a D e act v P).U) :=
  WeilTower.Site.geometric (F := form J) (ψ := d) Q G (transition C hm a ν d (digits_surjective C D.prime D.order D.size))
    (D.frameAt_compatible e a act) (atLevel C a ν m) (atResidue C a)
    (C.digits (digits_surjective C D.prime D.order D.size)) hm
    ((C.ker m _).mpr (dvd_refl _)) (square C hm a ν)
    (switches_nil (ι := ι) D.prime D.order (char_p C D.order) (C.residue_onto hm) (C.nilpotent hm)) (fun t => reduce_scalar C hm (C.fJ m t))
    (lift_pair (m := m) C a ν) (fun _ => rfl) D.complete C.uniformizer v fixed P s base res

end ECPoints.PrimePowerSwitch
