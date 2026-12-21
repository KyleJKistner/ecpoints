import Selmer.Transfer
import Selmer.ProjectiveTablesRing

/-!
# Transport before specifying the next coefficient

The coordinate identity produced by the marked arithmetic comparison
gives two elementary comparison steps. Neither step needs a condition
on the order of the computed coefficient. This observation lets us
test any prescribed target in the socle in both directions.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Global.Prime.Excision.Joined
open Selmer Matrix DualNumber TrivSqZeroExt ProjectiveTables
open scoped Selmer.Pairing

variable {E d : Type*} [CommRing E] [StarRing E] [Fintype d] [DecidableEq d]
  {I : Ideal E} [hI : I.IsMaximal] {n : ℕ} {M H P : Matrix d d E}

theorem coordinates (nil : I ^ n = ⊥)
    (hp : P.map (Ideal.Quotient.mk I) = 1) (eq : Pᴴ * M * P = H) :
    Transfer.Joined I M H := by
  have hs (r : E) (hr : r ∈ I) : star r ∈ I := by
    apply Ideal.IsPrime.mem_of_pow_mem hI.isPrime n
    have h := Ideal.pow_mem_pow hr n
    rw [nil,Ideal.mem_bot] at h
    rw [← star_pow,h,star_zero]
    exact I.zero_mem
  have hz : (P - 1).map (Ideal.Quotient.mk I) = 0 := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), hp, sub_self]
  have h := Normalize.zero_mod_iff.mp hz
  have hh : (Pᴴ - 1).map (Ideal.Quotient.mk I) = 0 := by
    rw [← Matrix.conjTranspose_one (n := d) (α := E), ← Matrix.conjTranspose_sub]
    exact Normalize.zero_mod_iff.mpr fun i j => hs _ (h j i)
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)] at hh
  have h1 : (1 : Matrix d d E).map (Ideal.Quotient.mk I) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have hL : Transfer.Step I M (Pᴴ * M) :=
    ⟨1,Pᴴ,mul_one _,h1,sub_eq_zero.mp hh⟩
  have hR : Transfer.Step I H (Pᴴ * M) :=
    ⟨P,1,eq.trans (one_mul H).symm,hp,h1⟩
  exact .trans _ _ _ (.rel _ _ hL) (.symm _ _ (.rel _ _ hR))

variable {R k : Type*} [CommRing R] [Field k] {ρ : R →+* k}
  {A : Matrix d d R[ε]} {Z : Matrix d d R} {l : ℕ}

theorem test (h : Transfer.Joined (JetRing.m ρ) A (Pairing.deform 0 Z))
    (nil : RingHom.ker ρ ^ (l+1) = ⊥) (Y : Matrix d d R)
    (ann : ∀ r ∈ RingHom.ker ρ, ∀ i j, r * Y i j = 0) :
    A = Pairing.deform 0 Y ↔ Z = Y := by
  have ha (r : R[ε]) (hr : r ∈ JetRing.m ρ) (i j : d) :
      r * Pairing.deform 0 Y i j = 0 := by
    apply TrivSqZeroExt.ext
    · simp
    · simpa only [DualNumber.snd_mul, Pairing.deform_fst, Pairing.deform_snd,
        Matrix.zero_apply, mul_zero, add_zero, snd_zero] using
        ann _ ((JetRing.mem _ _).mp hr) i j
  rw [Transfer.joined_iff (JetRing.nilpotent nil) h ha, Pairing.deform_inj, and_iff_right rfl]

theorem top (h : Transfer.Joined (JetRing.m ρ) A (Pairing.deform 0 Z))
    (nil : RingHom.ker ρ ^ (l+1) = ⊥) (Y : Matrix d d R)
    (high : ∀ i j, Y i j ∈ RingHom.ker ρ ^ l) :
    A = Pairing.deform 0 Y ↔ Z = Y := by
  apply test h nil
  intro r hr i j
  have t := Ideal.mul_mem_mul hr (high i j)
  rw [← pow_succ',nil] at t
  exact Ideal.mem_bot.mp t

end ECPoints.Global.Prime.Excision.Joined
#print axioms ECPoints.Global.Prime.Excision.Joined.coordinates
#print axioms ECPoints.Global.Prime.Excision.Joined.test
#print axioms ECPoints.Global.Prime.Excision.Joined.top
