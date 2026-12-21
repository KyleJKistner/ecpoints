import Selmer.GeoBaseline
import Selmer.FramePair

/-!
# Transporting a geometric division tower to a chosen Tate frame

The choice of frame is independent of any lifts used to establish
freeness. In particular a frame adapted to a geometric pairing can be
used without imposing a determinant property in an arbitrary basis.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.KummerPreimage.Tower
variable {Γ A R T V : Type*} [Group Γ] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] [AddCommGroup V] [Module R V]
  {π : R} {M : Γ →* AddMonoid.End A} {L : Γ →* Module.End R T}
  {N : Γ → Filter Γ} (W : Tower π L N M)
  (e : V ≃ₗ[R] T) (L' : Γ →* Module.End R V)
  (intertwine : ∀ g x, e (L' g x) = L g (e x))

def reframe : Tower π L' N M where
  φ := W.φ
  surj := W.surj
  commute := W.commute
  orbit := W.orbit
  t n := (W.t n).comp e.toLinearMap.toAddMonoidHom
  act n g x := by
    change W.t n (e (L' g x)) = M g (W.t n (e x))
    rw [intertwine,W.act]
  step n x := W.step n (e x)
  kernel n x := by
    change W.t n (e x) = 0 ↔ _
    rw [W.kernel]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨e.symm y,e.injective (by rw [map_smul,e.apply_symm_apply,hy])⟩
    · rintro ⟨z,rfl⟩
      exact ⟨e z,map_smul e _ _⟩
  separate x h := e.injective ((W.separate (e x) h).trans (map_zero e).symm)
  complete b hb hs := by
    obtain ⟨x,hx⟩ := W.complete b hb hs
    exact ⟨e.symm x,fun n => (congrArg (W.t n) (e.apply_symm_apply x)).trans (hx n)⟩

theorem reframe_compatible (c : W.Compatible) :
    (W.reframe e L' intertwine).Compatible := by
  intro n x
  change W.t n (e (π • x)) = W.φ (W.t n (e x))
  rw [map_smul,c]

end Selmer.KummerPreimage.Tower

namespace Selmer.Cyclo.Data.Geometric
open KummerPreimage SwitchRing Frame Matrix

variable {J k A : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  {p : ℕ} {C : Data J k p} [AddCommGroup A] [Module C.order A]
  {Γ I : Type*} [Group Γ] {N : Γ → Filter Γ} {M : Γ →* AddMonoid.End A}
  (D : C.Geometric M N I) (e : (Two → J) ≃ₗ[J] D.T)

def frameMatrix : Γ →* Matrix Two Two J := KummerPreimage.matrices D.action e

theorem frame_intertwine (g : Γ) (x : Two → J) :
    e (integral (D.frameMatrix e) g x) = D.action g (e x) := by
  change e ((1 : J) • (actionColumns D.action e g *ᵥ x)) = _
  rw [one_smul,actionColumns_apply,e.apply_symm_apply]

def frame : Tower C.π (integral (D.frameMatrix e)) N M :=
  D.tower.reframe e _ (D.frame_intertwine e)

theorem frame_compatible : (D.frame e).Compatible :=
  D.tower.reframe_compatible e _ (D.frame_intertwine e) D.compatible

theorem frame_projection (m : ℕ) (x : Two → J) :
    (D.frame e).t m x = D.tower.t m (e x) := rfl

variable (a : Γ →* Matrix Two Two J)
  (act : ∀ g x, e (a g *ᵥ x) = D.action g (e x))

def frameAt : Tower C.π (integral a) N M :=
  D.tower.reframe e _ (fun g x => by
    change e ((1 : J) • (a g *ᵥ x)) = _
    rw [one_smul,act])

theorem frameAt_compatible : (D.frameAt e a act).Compatible :=
  D.tower.reframe_compatible e _ _ D.compatible

theorem frameAt_projection (m : ℕ) (x : Two → J) :
    (D.frameAt e a act).t m x = D.tower.t m (e x) := rfl

end Selmer.Cyclo.Data.Geometric

#print axioms Selmer.KummerPreimage.Tower.reframe
#print axioms Selmer.KummerPreimage.Tower.reframe_compatible
#print axioms Selmer.Cyclo.Data.Geometric.frame
#print axioms Selmer.Cyclo.Data.Geometric.frame_compatible
#print axioms Selmer.Cyclo.Data.Geometric.frameAt
#print axioms Selmer.Cyclo.Data.Geometric.frameAt_compatible
