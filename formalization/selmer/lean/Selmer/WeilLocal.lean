import Selmer.WeilLocalPower
import Selmer.WeilLocalPlaces
import Selmer.TowerBaseline

/-!
# Fixed places from one global Tate tower

The global finite quotient, the global residual quotient and the
baseline determine both coefficient maps at each retained place.
The local decomposition is calculated from geometric points. Its
positive terms serve both for the switch family and for its residual
rank comparison. Place.zero deals with the other places.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilLocal.Place
open Filter Primitive Bar ContinuousFibre KummerControl KummerPreimage
open SwitchRing Boundary Normalize ResidualRows KummerPreimage.Tower

variable {S Γ A ι σ : Type*} [CommRing S] [StarRing S] [Finite S]
  [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {p : ℕ} [NeZero p]
  {sites : Sites Γ A} {N : Γ → Filter Γ} {O : ∀ v, sites.D v → Filter (sites.D v)}
  {a : Γ →* Matrix ι ι S} {ν : Γ →* Switches σ p} (Q : FixedDiagram sites N O a ν)
  {k V : Type*} [Field k] [StarRing k] [AddCommGroup V] [Module k V]
  {L₀ : Γ →* Module.End k V} (D : Diagram sites L₀ N O)
  {r : (ι → GroupRing S (Switches σ p)) →+ V}
  {f' : Translation.Form (GroupRing S (Switches σ p)) (ι → GroupRing S (Switches σ p))}
  {χ' : Γ →* GroupRing S (Switches σ p)}
  {f₀ : Translation.Form k V} {χ₀ : Γ →* k}
  (red : Chart.Transition r f' χ' f₀ χ₀ (universal a ν) L₀)
  {R T Z : Type} [CommRing R] [StarRing R] [IsDomain R] [CharZero R] [WfDvdMonoid R]
  {π : R} {m : ℕ} [AddCommGroup T] [Module R T] [AddCommGroup Z]
  {L : Γ →* Module.End R T} {M : Γ →* AddMonoid.End Z}
  {W : Tower π L N M} (c : W.Compatible)
  (B : Level π m L (specialized a ν 1)) (q : Level π 1 L L₀)
  {f : Translation.Form R T} {χ : Γ →* R}

set_option maxHeartbeats 2200000 in
/-- All compatibility conditions except the splitting-field data are
global coefficient identities. In particular no new identification of
the specialized geometric torsion groups is required at this place. -/
def ofTower (hm : 0 < m) (kill₀ : B.ρ (π ^ m) = 0) (kill : q.ρ π = 0)
    (square : ∀ t, r (embed (Switches σ p) (B.p t)) = q.p t)
    {n : ℕ} (nil : RingHom.ker red.ρ ^ n = ⊥)
    (sc : ∀ x, red.ρ (scalar (Switches σ p) (B.ρ x)) = q.ρ x)
    (pair : ∀ x y, scalar (Switches σ p) (B.ρ (f.pair x y)) =
      f'.pair (embed (Switches σ p) (B.p x)) (embed (Switches σ p) (B.p y)))
    (char : ∀ g, scalar (Switches σ p) (B.ρ (χ g)) = χ' g)
    (digits : Digits π) (complete : Complete π) (uniform : Uniformizer π)
    (v : A) (fixed : ∀ g, ν (sites.loc v g) = 1)
    (P : LocalPoints W (sites.loc v) (O v)) [Finite (P.v.localTower.quotient 1)]
    (s : Data P.v.localTower f (χ.comp (sites.loc v)))
    (base : Q.base.pos v = ((P.data c digits).decomposition complete uniform).positive
      (Tower.Place.localLevel B (sites.loc v)))
    (res : D.pos v = ((P.data c digits).decomposition complete uniform).positive
      (Tower.Place.localLevel q (sites.loc v))) :
    Place Q D red (geometricLayers c B q) v
      (Fintype.card ((P.data c digits).decomposition complete uniform).U) :=
  geometric Q D red (geometricLayers c B q) v fixed
    ((P.data c digits).decomposition complete uniform) s
    (Tower.Place.localLevel B (sites.loc v)) hm kill₀ (P.v.identify c B) base
    (Tower.Place.localLevel q (sites.loc v)) kill res square nil sc pair
    (fun g => char (sites.loc v g))

end Selmer.WeilLocal.Place

#print axioms Selmer.WeilLocal.Data.primitive
#print axioms Selmer.WeilLocal.Data.mixed_good
#print axioms Selmer.WeilLocal.Data.fixedChart
#print axioms Selmer.WeilLocal.Place.ofTower
#print axioms Selmer.WeilLocal.Place.zero
#print axioms Selmer.WeilLocal.Place.baseline
#print axioms Selmer.WeilLocal.Place.charts
