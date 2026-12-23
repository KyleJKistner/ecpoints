import MRField.Release.ScoutLatAction

/-!
# Actions on lattice quotients and on the image of a scaled projector
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5500
namespace MRScout.Lattice
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G]
  {ρ σ : DiscreteAction G M} {α β : DiscreteAction G N} {γ : DiscreteAction G W}
  {L : Scale D E l} {R : Scale D E t} {P : Family D Z} {s : G → Z → Z}

namespace Index
variable (I : Index D l) (a : DiscreteAction G M)

def Invariant : Prop := ∀ g x, x ∈ I.H → a.act g x ∈ I.H

theorem preserves (h : I.Invariant a) : I.scale.Preserves a := by
  intro g x hx
  change I.proj (a.act g x) = 0
  exact (QuotientAddGroup.eq_zero_iff _).mpr (h g x ((QuotientAddGroup.eq_zero_iff _).mp hx))

def action (h : I.Invariant a) := I.scale.action a (I.preserves a h)

theorem carries (h : I.Invariant a) (stable : a.stable D) : Carries I.scale a (I.action a h) :=
  I.scale.carries a _ (fun g x => Pass.commute stable l g x)

end Index

namespace Projector
variable (u : Projector D l) (a : DiscreteAction G M)

theorem preserves (h : a.stable u.e) : u.scale.Preserves a := by
  intro g x hx
  have e : u.e x = 0 := congrArg Subtype.val (show u.scale.out x = 0 from hx)
  change u.scale.out (a.act g x) = 0
  apply Subtype.ext
  change u.e (a.act g x) = 0
  have hm : u.e (a.act g x) = a.act g (u.e x) := DFunLike.congr_fun (h g).symm.eq x
  rw [hm,e,map_zero]

def action (h : a.stable u.e) := u.scale.action a (u.preserves a h)

theorem carries (h : a.stable u.e) : Carries u.scale a (u.action a h) :=
  u.scale.carries a _ (fun g x => DFunLike.congr_fun (h g).symm.eq x)

theorem transfer (hd : a.stable D) (h : a.stable u.e)
    (I : Index u.operator t) (hi : I.Invariant (u.action a h)) :
    Carries (u.scale.comp I.scale) a (I.action _ hi) :=
  (u.carries a h).comp (I.carries _ hi ((u.carries a h).stable hd))

end Projector

end MRScout.Lattice
#print axioms MRScout.Lattice.Index.carries
#print axioms MRScout.Lattice.Projector.carries
#print axioms MRScout.Lattice.Projector.transfer
