import MRField.AtPlace
import MRField.FixedPool
import MRField.MarkedCondition
import MRField.Residual
import MRField.SelmerSize

/-!
# Unconditional finiteness and the precision lemma for actual twisted cocycles

The length bound is in terms of the dimension of the residual cocycle
group, including coboundaries.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace Change
open Orbit
variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
    {p a : ℕ} [hp : Fact p.Prime] (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)

open LiftGap MRChecks.Windows

section Ramification
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Ambient Isogeny Frobenius Filter NumberField

local notation "B" => Arch.number k

/-- A continuous discrete reading kills inertia outside the discriminant of
the finite field cut out by its kernel. -/
theorem eventually_trivial_on_inertia {U : Type} [Group U] (ψ : SAV.GK k →* U)
    (lc : IsLocallyConstant ψ) :
    ∀ᶠ r : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar r.val, inertiaRegion ι k ≤ ψ.ker := by
  let R := ψ.ker.comap (Arch.group k).symm.toMonoidHom
  have op : IsOpen (R : Set (OAI.NumberTheory.Transcendence.GK B)) := (lc.comp_continuous (Arch.continuous_back k)) {1}
  obtain ⟨L,hL,_,eq⟩ := exists_GKrel_eq R op
  let m := (discr L).natAbs
  have pos : 0 < m := Int.natAbs_pos.mpr (discr_ne_zero L)
  have finite : {r : Nat.Primes | r.val ∣ m}.Finite := by
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    exact (Set.finite_Iic m).subset (by
      rintro _ ⟨r,hr,rfl⟩
      exact Nat.le_of_dvd pos hr)
  have good : ∀ᶠ r : Nat.Primes in cofinite, ¬ r.val ∣ m :=
    eventually_cofinite.mpr (by simpa only [not_not] using finite)
  filter_upwards [good] with r hr
  have clear : Clear L r := clear_iff.mpr fun hd => hr (by simpa [m] using Int.natAbs_dvd_natAbs.mpr hd)
  rintro ι _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
  change resK B ι g ∈ R
  rw [← eq]
  exact (mem_localGal L ι).mp (clear ι hg)

/-- The quotient by zero puts the original cocycle under the good-place
inertia lemma without changing its coefficients. -/
theorem selmer_zero_on_inertia (hc : IsLocallyConstant φ) (n : ℕ) (z : selmer A φ hc n) {r : Nat.Primes} (hr : Good A p r)
    (ι : qbar →+* Qpbar r.val) {g : SAV.GK k}
    (hg : g ∈ inertiaRegion ι k) (hφ : φ g = 1) : z.val.val g = 0 := by
  let N : Kernel (model A φ hc) (D A p a k) 0 := ⟨⊥,bot_le,fun _ => bot_le,bot_le⟩
  have tors (t : SAV.GK k) : (p^n) • (N.toQuotient z.val).val t = 0 := by
    change (p^n) • N.q (z.val.val t) = 0
    rw [← map_nsmul, (ramified p a (pointAction A k) φ hc).killed
      ((selmer_iff A φ hc _ n).mp z.prop t), map_zero]
  have h : N.q (z.val.val g) = 0 :=
    vanish ι hr N (N.toQuotient z.val).prop tors hg hφ
  have back := congrArg N.returnMap h
  rw [N.recover,map_zero,pow_zero] at back
  exact back

/-- At fixed precision all cocycles lie in one finite pool. -/
theorem all_finite (hc : IsLocallyConstant φ) (n : ℕ) : Finite (selmer A φ hc n) := by
  let P := fun r : Nat.Primes => Good A p r ∧
    ∀ ι : qbar →+* Qpbar r.val, inertiaRegion ι k ≤ φ.ker
  have hP : ∀ᶠ r in cofinite, P r := (good_primes A p).and (eventually_trivial_on_inertia φ hc)
  have : Finite (level (D A p a k) n) := finite_level p a A n
  have := finite_fixed (model A φ hc) (level (D A p a k) n) P hP
  have mem (z : selmer A φ hc n) :
      z.val.val ∈ fixedPool (model A φ hc) (level (D A p a k) n) P := by
    refine ⟨z.val.prop.1,fun g => (level.mem _ _).mpr ((selmer_iff A φ hc _ n).mp z.prop g),?_⟩
    exact fun r hr ι g hg => selmer_zero_on_inertia A φ hc n z hr.1 ι hg (hr.2 ι hg)
  exact Finite.of_injective (fun z => (⟨_,mem z⟩ :
    fixedPool (model A φ hc) (level (D A p a k) n) P))
    (fun _ _ h => by
      have e := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext e))

theorem finite_ker (hc : IsLocallyConstant φ) : Finite (parameter A φ hc).ker := by
  have h := all_finite A φ hc 1
  rw [selmer,level.one] at h
  exact h

end Ramification

def excluded (hc : IsLocallyConstant φ) : Finset ℕ :=
  have := finite_ker A φ hc
  lengths (parameter A φ hc)

theorem excluded_bound (hc : IsLocallyConstant φ) :
    (excluded A φ hc).card ≤ dimension A φ hc := by
  have := finite_ker A φ hc
  exact count_drops A φ hc

theorem raise (hc : IsLocallyConstant φ) {b N n : ℕ}
    (h : free (excluded A φ hc) b N) (hb : b ≤ n) (hn : n ≤ N)
    (x : selmer A φ hc n) :
    ∃ y : selmer A φ hc N, ∀ g,
      (D A p a k ^ (N-n+b)) (y.val.val g) = (D A p a k ^ b) (x.val.val g) := by
  have := finite_ker A φ hc
  let d := parameter A φ hc
  obtain ⟨y,hy,he⟩ := at_level d (plateau d h) hb hn x.val x.prop
  refine ⟨⟨y,hy⟩,fun g => ?_⟩
  have e := congrArg (fun w : allowed A φ hc => w.val g) he
  change ((parameter A φ hc ^ _) y).val g = ((parameter A φ hc ^ _) x.val).val g at e
  rw [parameter_value,parameter_value] at e
  exact e

theorem raise_other (hc : IsLocallyConstant φ)
    {M : Type} [AddCommGroup M] {E : AddMonoid.End M} {l b N n : ℕ}
    (h : free (excluded A φ hc) b N) (c : Compare (parameter A φ hc) E l)
    (hb : b+l ≤ n) (hn : n ≤ N) (x : M) (hx : (E ^ n) x = 0) :
    ∃ y, (E ^ (N-l)) y = 0 ∧ (E ^ (N-n+b)) y = (E ^ (b+l)) x := by
  have := finite_ker A φ hc
  exact across _ h c hb hn x hx

end Change
end MRField
#print axioms MRField.Change.eventually_trivial_on_inertia
#print axioms MRField.Change.selmer_zero_on_inertia
#print axioms MRField.Change.all_finite
#print axioms MRField.Change.finite_ker
#print axioms MRField.Change.excluded_bound
#print axioms MRField.Change.raise
#print axioms MRField.Change.raise_other
