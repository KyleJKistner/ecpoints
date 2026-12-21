import Selmer.PrimeLaw
import Selmer.Scalar
import Selmer.Kummer

/-!
# The actual joint image of the restriction and the scalar radical

No family of scalar groups, scalar surjections or degree bounds is
supplied. The group for u is the joint image on the test field and
one weighted product of radicals. Even if its scalar is already
determined by the first coordinate, the proof is unchanged.
-/
set_option autoImplicit false
noncomputable section

namespace Selmer.PrimeImage
open Selection Fintype Multiplicative
open scoped Classical

variable {G M A B : Type} [Group G] [Group M] {p k : ℕ}
  [Fintype B] (L : Model G M A B p k) (u : Vec B p k)

def reading : G →* Multiplicative (ZMod (p^k)) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (Probe.dot u (L.κ g).toAdd)) (by
    intro g h
    simp only [map_mul, toAdd_mul, Probe.dot, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, ofAdd_add])

def joint := L.r.prod (reading L u)

abbrev Small := (joint L u).range

def finite [Fintype G] : Fintype (Small L u) :=
  Fintype.ofSurjective (joint L u).rangeRestrict (joint L u).rangeRestrict_surjective

def probe (onto : Function.Surjective L.r) : ClassCounts.Scalar L u (Small L u) where
  τ := (joint L u).rangeRestrict
  π := (MonoidHom.fst _ _).comp (joint L u).range.subtype
  ρ := (MonoidHom.snd _ _).comp (joint L u).range.subtype
  onto := (joint L u).rangeRestrict_surjective
  ontoπ := by
    intro m
    obtain ⟨g,rfl⟩ := onto m
    exact ⟨(joint L u).rangeRestrict g,rfl⟩
  joint := fun _ _ he => Subtype.ext he
  restrict := fun _ => rfl
  scalar := fun _ => rfl

/-- The quotient precisely records the action on the indicated radical
and the restriction to M. In particular, the field action need not
separate different vectors over a fixed element of M. -/
theorem kernel_description [NeZero p] {R : Type*} [CommGroup R]
    (D : Kummer.Radicals G B R (p^k)) (fixed : D.Fixed)
    (matchκ : L.κ = D.κ fixed) (g h : G) :
    (joint L u).rangeRestrict g = (joint L u).rangeRestrict h ↔
      L.r g = L.r h ∧ D.act g (D.radical u) = D.act h (D.radical u) := by
  rw [Subtype.ext_iff, D.same_action_iff fixed]
  change (L.r g, Multiplicative.ofAdd (Probe.dot u (L.κ g).toAdd)) =
    (L.r h, Multiplicative.ofAdd (Probe.dot u (L.κ h).toAdd)) ↔ _
  rw [Prod.mk.injEq, Multiplicative.ofAdd.injective.eq_iff, matchκ]

def NoQuadratic (H : Type) [Group H] : Prop :=
  ∀ {C : Type} [Group C] [Fintype C] (χ : H →* C), card C = 2 → ¬Function.Surjective χ

private theorem exponent {n : ℕ} (x : Multiplicative (ZMod n)) : x ^ n = 1 := by
  have zero : (n : ZMod n) = 0 := by
    cases n with
    | zero => exact Nat.cast_zero
    | succ n =>
      change (↑(n+1 : ℕ) : Fin (n+1)) = 0
      rw [Fin.ext_iff, Fin.val_natCast, Nat.mod_self, Fin.val_zero]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, nsmul_eq_mul, zero, zero_mul, toAdd_one]

variable {K : Type*} [Field K] (ρ : M →* Scalar.Plane K)

/-- Attaching the one scalar never introduces a quadratic quotient.
All the torsion hypotheses concern M alone. -/
theorem no_quadratic (onto : Function.Surjective L.r) (odd : Odd p) (char : (p : K) = 0)
    (full : Scalar.Full ρ) (special : Scalar.Special ρ)
    (kill : ∀ m, ρ m = 1 → ∃ n : ℕ, m ^ (p ^ n) = 1) :
    NoQuadratic (Small L u) := by
  let Q := probe L u onto
  have hfull : Scalar.Full (ρ.comp Q.π) := by
    intro a b c d h
    obtain ⟨m,hm⟩ := full a b c d h
    obtain ⟨g,rfl⟩ := Q.ontoπ m
    exact ⟨g,hm⟩
  have hspec : Scalar.Special (ρ.comp Q.π) := fun g => special (Q.π g)
  have ker (g : Small L u) (hg : (ρ.comp Q.π) g = 1) :
      ∃ n : ℕ, g ^ (p ^ n) = 1 := by
    obtain ⟨n,hn⟩ := kill (Q.π g) hg
    refine ⟨n+k,Q.joint ?_⟩
    rw [MonoidHom.prod_apply, MonoidHom.prod_apply, map_one, map_one, map_pow, map_pow]
    refine Prod.ext ?_ ?_
    · change Q.π g ^ (p ^ (n+k)) = 1
      rw [pow_add, pow_mul, hn, one_pow]
    · change Q.ρ g ^ (p ^ (n+k)) = 1
      rw [Nat.add_comm, pow_add, pow_mul, exponent, one_pow]
  intro C _ _ χ hC
  exact Scalar.no_quadratic_plane _ hfull hspec odd char ker χ hC

end Selmer.PrimeImage

#print axioms Selmer.PrimeImage.probe
#print axioms Selmer.PrimeImage.kernel_description
#print axioms Selmer.PrimeImage.no_quadratic
