import MRField.Drops
import MRChecks.Lifted
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Nat.Prime.Basic

/-!
# Direct use of the first-digit argument in MRField

Keep the working lattice throughout MRChecks. The loss for changing lattices
is paid once, in the precision supplied by MRField.LiftGap.across. Low is
the image of the transition out of Mid, so reduction from High is surjective.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRScout.FieldLadder
open MRField MRField.LiftGap

variable {Y X : Type} [AddCommGroup Y] [AddCommGroup X]
  (D : AddMonoid.End Y) (E : AddMonoid.End X)

/-- Each dropped subgroup has order a distinct strictly smaller power of p. -/
theorem rank_bound [Finite D.ker] {p r : ℕ} (hp : p.Prime)
    (hsize : Nat.card D.ker ∣ p^r) : (lengths D).card ≤ r := by
  let B := (Finset.range r).image (fun n => p^n)
  have h : Set.MapsTo (fun i => Nat.card (digits D (i+1))) (changes D) (B : Set ℕ) := by
    intro i hi
    have e := (AddSubgroup.card_dvd_of_le (in_ker D (i+1))).trans hsize
    obtain ⟨k,hk,eq⟩ := (Nat.dvd_prime_pow hp).mp e
    have bound := ((changed D i hi).trans_le
      (AddSubgroup.card_le_of_le (in_ker D i))).trans_le (Nat.le_of_dvd (pow_pos hp.pos _) hsize)
    have hlt : k < r := lt_of_le_of_ne hk (by intro he; rw [he] at eq; exact bound.ne eq)
    exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hlt,eq.symm⟩
  refine Finset.card_image_le.trans ?_
  have b := Set.ncard_le_ncard_of_injOn _ h (inj D) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset,Set.ncard_eq_toFinset_card _ (few D)] at b
  exact b.trans (Finset.card_image_le.trans (Finset.card_range _).le)

def cut (n d : ℕ) : level E n →+ X :=
  (E ^ d : AddMonoid.End X).comp (level E n).subtype

def reduce {n m : ℕ} (d : ℕ) (hn : n ≤ m) :
    level E m →+ (cut E n d).range :=
  (cut E m (m-n+d)).codRestrict _ fun y => by
    have h : (E ^ (m-n)) y.val ∈ level E n := by
      rw [level.mem,← end_mul,← pow_add,Nat.add_sub_of_le hn]
      exact y.property
    refine ⟨⟨_,h⟩,?_⟩
    change (E ^ d) ((E ^ (m-n)) y.val) = (E ^ (m-n+d)) y.val
    rw [← end_mul,← pow_add,Nat.add_comm]

open Finset MRChecks MRChecks.Lifted MRChecks.Expansion MRChecks.Power
open MRChecks.Action MRChecks.Digits MRChecks.Cochains MRChecks.Interpolation

variable {ι R S G M T : Type} [DecidableEq ι] [CommRing R] [CommRing S]
    [Group G] [AddCommGroup M] [Module S M] [DistribMulAction G M]
    [AddCommGroup T] [DistribMulAction G T]
    {π : R} {z : ι} {J : Finset ι} (A : Box π z J G S M T)
    {Place : Type} {P : Place → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (L : Tests A P) {l b N : ℕ}

/-- The working group is X. Only the easier comparison group Y needs a
finite kernel. Representatives at different precisions need not be additive. -/
def ladder [Finite D.ker] (c : Compare D E l)
    (gap : Windows.free (lengths D) b N) (ub : b+l+2 ≤ #J) (enough : l+(#J+2) ≤ N)
    (mid : level E (#J) → G → A.U) (high : level E (N-l) → G → A.U)
    (enter : Global A (#J) (evaluation A) → Local A L (#J) (evaluation A) →
      ∃ x, mid x = evaluation A)
    (cong : ∀ x y, (E ^ (N- #J+b)) (y : level E (N-l)).val =
      (E ^ (b+l)) (x : level E (#J)).val →
      ∀ g, high y g - mid x g ∈ multiples π (#J-(b+l)) A.U)
    (global : ∀ y, Global A (N-l) (high y))
    (local_test : ∀ y, Local A L (N-l) (high y)) :
    Ladder A L := by
  have hn : #J ≤ N-l := by omega
  have eq : N-l- #J+(b+l) = N- #J+b := by omega
  exact {
    W := A.U, up := LinearMap.id, back := LinearMap.id, l := 0, b := b+l, N := N-l
    ub := by omega, enough := by omega
    back_up := by intro; rw [pow_zero,one_smul]; rfl
    up_back := by intro; rw [pow_zero,one_smul]; rfl
    I := Empty, C := Empty → R
    div := fun _ => ⟨0, funext fun j => nomatch j⟩
    lengths := Empty.elim
    gap := fun j => nomatch j
    Low := (cut E (#J) (b+l)).range, Mid := level E (#J), High := level E (N-l)
    low := 0, mid := 0, high := 0
    forget := (cut E (#J) (b+l)).rangeRestrict
    reduce := reduce E (b+l) hn
    imageM := fun _ j => nomatch j
    ontoH := fun _ _ => ⟨0,funext fun j => nomatch j⟩
    cmpM := fun _ => funext fun j => nomatch j
    cmpH := fun _ => funext fun j => nomatch j
    kernel := by
      intro a _
      obtain ⟨x,hx⟩ := a.property
      obtain ⟨y,hy,he⟩ := across D gap c (by omega : b+l ≤ #J) (by omega)
        x.val x.property
      refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
      change (E ^ (N-l- #J+(b+l))) y = a.val
      rw [eq,he]
      exact hx
    middle := mid, last := high, enter := enter
    congruence := by
      intro x y h
      apply cong x y
      rw [← eq]
      exact congrArg Subtype.val h
    cocycle := global
    finite := local_test }

end MRScout.FieldLadder

#print axioms MRScout.FieldLadder.rank_bound
#print axioms MRScout.FieldLadder.reduce
#print axioms MRScout.FieldLadder.ladder
