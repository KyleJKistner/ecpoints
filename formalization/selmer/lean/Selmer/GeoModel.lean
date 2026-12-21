import Selmer.GeoInfinite
import Selmer.KummerControlRank

/-!
# A local model from geometric data and generators

The presentation can use the kernel of any surjection from a projective
module. A presentation by residue generators gives the minimality test,
and a diagonal decomposition gives the two finite free terms explicitly.
All levels use the same integral lift.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Tower.Points
open Filter Primitive Bar ContinuousFibre FibreSubgroup KummerControl

universe uA uT u₀ u₁ uR uI uU

variable {G D S V : Type*} {A : Type uA} {R : Type uR} {T : Type uT} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] [AddCommGroup D] [Module R D]
  [CommRing S] [AddCommGroup V] [Module S V]
  {π : R} {M : G →* AddMonoid.End A} {L : G →* Module.End R T}
  {N : G → Filter G} {J : G →* Module.End R D}
  {W : Tower π L N M} {E : Embedding J M} (P : W.Points E)
  {L' : G →* Module.End S V} {m : ℕ} {f : R →+* S}
  (Q : Level π m L L') (X : GlobalTorsion.Sequence f (π ^ m) L' J)
  (identify : ∀ t, W.t m t = E.i (X.i (Q.p t)))

abbrev subgroup := W.integral P.digits P.compat

include P in
theorem lattice : Lattice π L N := W.lattice P.compat (FixedFinite.bound W P.torsion)

section Lift
variable {Y₀ : Type u₀} {Y₁ : Type u₁} [AddCommGroup Y₀] [Module R Y₀] [AddCommGroup Y₁] [Module R Y₁]
  {F : Presentation P.subgroup Y₀ Y₁}

include identify in
def modelOfLift (U : F.Lift P.lattice) : Model X (U.positive Q) P.infinite where
  A := A
  M := M
  E := E
  T := T
  L := L
  K := P.lattice
  W := W
  Q := Q
  identify := identify
  P := P.subgroup
  integral := W.mem_integral P.digits P.compat
  infinite := P.mem_infinite
  Y₀ := Y₀
  Y₁ := Y₁
  F := F
  U := U
  positive := rfl

include identify in
theorem certifiedOfLift (U : F.Lift P.lattice) :
    Certified.{_,_,_,_,_,uA,uT,u₀,u₁} X (U.positive Q) P.infinite :=
  Or.inl ⟨P.modelOfLift Q X identify U⟩

end Lift

section Generated
variable {Y : Type u₁} [AddCommGroup Y] [Module R Y]
  (gen : Y →ₗ[R] P.subgroup) (onto : Function.Surjective gen)

def presentation : Presentation P.subgroup (LinearMap.ker gen) Y where
  d := (LinearMap.ker gen).subtype
  gen := gen
  onto := onto
  relations y hy := ⟨⟨y,hy⟩,rfl⟩
  zero x := x.property
  saturated := W.saturated P.digits P.compat

theorem minimal (residue : ∀ y, gen y = 0 → ∃ z, y = π • z) :
    (P.presentation gen onto).Minimal :=
  ⟨fun _ _ h => Subtype.ext h,fun x => residue x.val x.property⟩

variable [Module.Projective R Y]

def lift := (P.presentation gen onto).lift P.lattice

include identify in
def model : Model X ((P.lift gen onto).positive Q) P.infinite :=
  P.modelOfLift Q X identify (P.lift gen onto)

include identify in
theorem certified : Certified.{_,_,_,_,_,uA,uT,u₁,u₁} X ((P.lift gen onto).positive Q) P.infinite :=
  Or.inl ⟨P.model Q X identify gen onto⟩

end Generated

section Diagonal
variable {I : Type uI} {U : Type uU} [Fintype I] [Fintype U]
  (n : I → ℕ) (e : P.subgroup ≃ₗ[R] Diagonal.group π n U)

def diagonal := Diagonal.lift n e (W.saturated P.digits P.compat) P.lattice

include identify in
theorem certifiedDiagonal :
    Certified.{_,_,_,_,_,uA,uT,max uI uR,max uU uI uR} X ((P.diagonal n e).positive Q) P.infinite :=
  P.certifiedOfLift Q X identify (P.diagonal n e)

end Diagonal
end Selmer.KummerPreimage.Tower.Points

#print axioms Selmer.KummerPreimage.Tower.Points.modelOfLift
#print axioms Selmer.KummerPreimage.Tower.Points.certified
#print axioms Selmer.KummerPreimage.Tower.Points.minimal
#print axioms Selmer.KummerPreimage.Tower.Points.certifiedDiagonal
