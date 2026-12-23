import MRField.Release.ScoutLatPull
import MRField.Release.ScoutPerfect

/-!
# Quotients by arbitrary parameter-stable subgroups of a finite level

On the divisible group a lattice change is modeled by killing H inside
the l-th kernel. The return map multiplies a representative by D^l.
The canonical second module is obtained from the same radical construction.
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
open MRScout.Reduction

structure Index (D : AddMonoid.End M) (l : ℕ) where
  H : AddSubgroup M
  stable : ∀ x, x ∈ H → D x ∈ H
  killed : H ≤ level D l

namespace Index
variable (I : Index D l)

abbrev space := M ⧸ I.H

def proj : M →+ I.space := QuotientAddGroup.mk' I.H

theorem onto : Surjective I.proj := QuotientAddGroup.mk'_surjective _

def operator : AddMonoid.End I.space :=
  QuotientAddGroup.lift I.H (I.proj.comp D) (by
    intro x hx
    exact (QuotientAddGroup.eq_zero_iff _).mpr (I.stable _ hx))

def restore : I.space →+ M :=
  QuotientAddGroup.lift I.H (D^l) I.killed

theorem restored (x : M) : I.restore (I.proj x) = (D^l) x := rfl

theorem map_parameter (x : M) : I.proj (D x) = I.operator (I.proj x) := rfl

def scale : Scale D I.operator l where
  out := I.proj
  back := I.restore
  onto := I.onto
  forward := I.map_parameter
  reverse x := by
    obtain ⟨v,rfl⟩ := I.onto x
    rw [← I.map_parameter,I.restored,I.restored,← end_mul,← pow_succ,pow_succ',end_mul]
  turn x := by
    obtain ⟨v,rfl⟩ := I.onto x
    rw [I.restored,powers _ I.map_parameter]

theorem composite (x : M) : I.scale.back (I.scale.out x) = (D^l) x := rfl

theorem cost (P : Family D Z) (h : Bounded P c) :
    Bounded (pull P I.scale I.scale) (c+l+l) :=
  bound P I.scale I.scale (fits P I.scale I.scale I.composite) h

theorem size (sur : Surjective D) (fin : Finite (level D l)) (r : ℕ) :
    Nat.card (level I.operator r) = Nat.card (level D r) := by
  have : Finite I.H := Finite.of_injective
    (AddSubgroup.inclusion I.killed) (AddSubgroup.inclusion_injective _)
  have : Finite I.proj.ker := by rw [proj,QuotientAddGroup.ker_mk'];infer_instance
  have e : (I.operator^r : AddMonoid.End I.space).comp I.proj = I.proj.comp (D^r) :=
    AddMonoidHom.ext fun x => (I.scale.out_pow r x).symm
  change Nat.card (I.operator^r : AddMonoid.End I.space).ker = Nat.card (D^r : AddMonoid.End M).ker
  apply mul_left_cancel₀ (show Nat.card I.proj.ker ≠ 0 from Nat.card_pos.ne')
  exact (SAV.card_ker_comp I.proj (I.operator^r) I.onto).symm.trans
    ((congrArg (fun g : M →+ I.space => Nat.card g.ker) e).trans
      ((SAV.card_ker_comp (D^r) I.proj (level.surj D r sur)).trans (mul_comm _ _)))

end Index

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  (P : Family D (Additive Kˣ)) (L : Scale D E l) (R : Scale D E t)
  (fit : Fits P L R) (bd : Bounded P c)
local notation "T" => pull P L R
local notation "b" => c+l+t
local notation "U" => parameter T b

def duality (fin : ∀ r, Finite (level D r)) (r : ℕ) :
    level U r ≃+ (level E r →+ Additive Kˣ) :=
  Perfect.perfect (quotient T b (bound P L R fit bd)) r
    (L.finite P.onto (fin _)) (L.finite P.onto (fin _))

end MRScout.Lattice
#print axioms MRScout.Lattice.Index.cost
#print axioms MRScout.Lattice.Index.size
#print axioms MRScout.Lattice.duality

