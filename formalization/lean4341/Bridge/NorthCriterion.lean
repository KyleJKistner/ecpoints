import Selmer.GeoPositive
import Selmer.ResidualSelmerEquiv

/-!
# Reading the residual positive condition on a geometric representative

It suffices to know the embedding on a full integral frame before
reduction. The criterion is independent of the choice of decomposition.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ECPoints.Global.NorthBridge
open Selmer KummerPreimage KummerPreimage.Tower
open Function Filter Primitive Bar ContinuousFibre FibreSubgroup KummerControl ResidualRows

universe uA uT uR

variable {G D S V : Type*} {A : Type uA} {R : Type uR} {T : Type uT}
  [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] [AddCommGroup D] [Module R D]
  [Field S] [AddCommGroup V] [Module S V]
  {π : R} {M : G →* AddMonoid.End A} {L : G →* Module.End R T}
  {N : G → Filter G} {J : G →* Module.End R D}
  {W : Tower π L N M} {E : Embedding J M} {P : W.Points E}


variable (C : P.Decomposition) {L' : G →* Module.End S V} {m : ℕ} {f : R →+* S}

theorem positive_criterion
    (Q : Level π m L L') (X : GlobalTorsion.Sequence f (π ^ m) L' J)
    (identify : ∀ t, W.t m t = E.i (X.i (Q.p t)))
    (i : V →+ A) (square : ∀ t, W.t m t = i (Q.p t)) (z : cycles L' N) :
    z.val ∈ localImage (C.positive Q) ↔ Principal M (i ∘ z.val) := by
  have h (v : V) : E.i (X.i v) = i v := by
    obtain ⟨t,rfl⟩ := Q.onto v
    exact (identify t).symm.trans (square t)
  rw [ResidualSelmerEquiv.localImage_iff,(C.control Q X identify).2,X.mapH_mk,P.mem_infinite]
  exact (congrArg (Principal M) (funext fun g => h (z.val g))).to_iff

end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.positive_criterion
