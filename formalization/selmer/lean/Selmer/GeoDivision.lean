import Selmer.GeoTate

/-!
# Constructing the geometric division tower

The input is a discrete action on points commuting with the uncompleted
order and surjectivity of a single isogeny. The inverse limit itself,
the completed coefficient action, the integral representation, and all
the tower comparison properties are constructed here.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.LocalOrder
open Primitive

variable {G R S A : Type*} [Group G] [CommRing R] [CommRing S]
  [AddCommGroup A] [Module S A] {π : R} {N : G → Filter G}
  (O : LocalOrder π S) (M : G →* AddMonoid.End A)
  (linear : ∀ g (s : S) a, M g (s • a) = s • M g a)

def action : G →* Module.End R (O.Tate A) where
  toFun g := {
    toFun x := ⟨fun n => M g (x.val n),by dsimp only; rw [x.property.1,map_zero],
      fun n => by dsimp only; rw [← linear,x.property.2]⟩
    map_add' x y := Subtype.ext (funext fun n => map_add (M g) (x.val n) (y.val n))
    map_smul' r x := Subtype.ext (funext fun n => linear g (O.approx n r) (x.val n)) }
  map_one' := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (funext fun n => show M 1 (x.val n) = x.val n by rw [map_one]; rfl)
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro x
    exact Subtype.ext (funext fun n => show M (g*h) (x.val n) = M g (M h (x.val n)) by
      rw [map_mul]; rfl)

variable (surj : Function.Surjective (O.isogeny A)) (orbit : ∀ a, LC₁ N (fun g => M g a))

def tower : Tower π (O.action M linear) N M where
  φ := O.isogeny A
  surj := surj
  commute g a := (linear g O.σ a).symm
  orbit := orbit
  t := O.atLevel
  act _ _ _ := rfl
  step n x := x.property.2 n
  kernel := O.kernel
  separate _ h := Subtype.ext (funext h)
  complete := O.complete

theorem compatible : (O.tower M linear surj orbit).Compatible :=
  fun n x => O.scalar_uniformizer n x

end Selmer.KummerPreimage.LocalOrder

#print axioms Selmer.KummerPreimage.LocalOrder.action
#print axioms Selmer.KummerPreimage.LocalOrder.tower
#print axioms Selmer.KummerPreimage.LocalOrder.compatible
