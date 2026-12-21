import Selmer.WeilLocalIsotropy

/-!
# Constructing splitting layers from p-power data

If π^e and p are associated, the geometric projection at exponent e n
lands in the p^n-torsion. This constructs the coordinate homomorphisms,
the coefficient expansion by conjugated basis products, and both bounds
on the scalar kernel. The splitting quotient can be the image of the
local character, including the trivial image.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilLocal
open Filter Primitive Bar ContinuousFibre KummerControl KummerPreimage

variable {R T G A : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  [Group G] [AddCommGroup A] {π : R} {L : G →* Module.End R T}
  {N : G → Filter G} {M : G →* AddMonoid.End A}
  {D : Subgroup G} (W : Tower π L N M) {p e n : ℕ} (ram : Associated (π ^ e) (p : R))

include ram in
theorem cofinal (n : ℕ) : π ^ (e*n) ∣ (p : R) ^ n ∧ (p : R) ^ n ∣ π ^ (e*n) := by
  rw [pow_mul]
  exact ⟨pow_dvd_pow_of_dvd ram.dvd n,pow_dvd_pow_of_dvd ram.dvd_dvd.2 n⟩

include ram in
theorem power_torsion (n : ℕ) (t : T) : (p ^ n) • W.t (e*n) t = 0 := by
  obtain ⟨r,hr⟩ := (cofinal ram n).1
  rw [← map_nsmul,← Nat.cast_smul_eq_nsmul R,Nat.cast_pow,hr,mul_smul]
  exact (W.kernel _ _).mpr ⟨r • t,rfl⟩

section Coordinates
variable {B V C : Type*} [CommRing B] [AddCommGroup V] [Module B V]
  [AddCommGroup C] {U : D →* Module.End B V} {J : D →* AddMonoid.End C}
  (E : Embedding U J)
  (tors : ∀ y : C, (p ^ n) • y = 0 → ∃ v, E.i v = y)
  (h : A →+ C)

include ram tors in
theorem project_exists (t : T) : ∃ v, E.i v = h (W.t (e*n) t) :=
  tors _ (by rw [← map_nsmul,power_torsion W ram,map_zero])

/-- The projections to finite torsion are determined by the geometric
projection and the inclusion of the untwisted torsion module. -/
def project : T →+ V where
  toFun t := (project_exists W ram E tors h t).choose
  map_zero' := by
    apply E.injective
    rw [(project_exists W ram E tors h _).choose_spec,map_zero,map_zero,map_zero]
  map_add' x y := by
    apply E.injective
    rw [map_add E.i,(project_exists W ram E tors h _).choose_spec,
      (project_exists W ram E tors h _).choose_spec,(project_exists W ram E tors h _).choose_spec,
      map_add,map_add]

theorem project_spec (t : T) :
    E.i (project W ram E tors h t) = h (W.t (e*n) t) :=
  (project_exists W ram E tors h t).choose_spec

variable [StarRing R] [StarRing B]
  {S X K : Type*} [CommRing S] [StarRing S] [AddCommGroup X] [Module S X] [Fintype K]
  {ψ : D →* B} {F : Translation.Form B V}

/-- The pairing comparison is tested on the untwisted copy only.
The full coefficient formula and the factorization through the
geometric torsion maps follow from expansion in a lattice basis. -/
def powerLayer {m : ℕ} (enough : m ≤ e*n)
    (f : Translation.Form R T) (χ : G →* R)
    (ρ : R →+* S) (onto : Function.Surjective ρ) (ker : ∀ r, ρ r = 0 ↔ (p : R) ^ n ∣ r)
    (ι : B →+* S) (char : ∀ g : D, ι (ψ g) = ρ (χ g.val))
    (tate : Weil (induced N D) F ψ E)
    (geom : K → A →+ C) (equiv : ∀ i (g : D) a, geom i (M g.val a) = J g (geom i a))
    (pairing : Translation.Form S X) (r : T → X) (i : V → X) (b : K → S)
    (pair : ∀ x y, ρ (f.pair x y) = pairing.pair (r x) (r y))
    (base : ∀ x y, pairing.pair (i x) (i y) = ι (F.pair x y))
    (expand : ∀ t (a : K → V), (∀ j, E.i (a j) = geom j (W.t (e*n) t)) →
      r t = ∑ j, b j • i (a j)) :
    Layer W D f χ m where
  S := S
  ρ := ρ
  onto := onto
  kill := ⟨e*n,(ker _).mpr (cofinal ram n).2⟩
  ker x hx := dvd_trans (pow_dvd_pow π enough) (dvd_trans (cofinal ram n).1 ((ker x).mp hx))
  B := B
  ι := ι
  ψ := ψ
  char := char
  C := C
  J := J
  V := V
  U := U
  E := E
  F := F
  tate := tate
  K := K
  n := e*n
  coord j := project W ram E tors (geom j)
  geom := geom
  equiv := equiv
  identify j := project_spec W ram E tors (geom j)
  coeff j l := b j * star (b l)
  pair := expand_pair f pairing F ρ ι r i (fun j => project W ram E tors (geom j)) b
    pair base (fun t => expand t _ (fun j => project_spec W ram E tors (geom j) t))

end Coordinates

variable [StarRing R] {f : Translation.Form R T} {χ : G →* R}

/-- Work with any finite character, including one that is not onto. -/
def Data.ofCharacter {I : Type*} [Group I] [Finite I]
    (base : Base π χ N) (nz : π ≠ 0) (nonunit : ¬IsUnit π)
    (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
    (inv : H₂ π χ N →ₗ[R] R) (inj : Function.Injective inv)
    (ν : G →* I) (cont : LC₁ N ν) (layers : ∀ m, Layer W ν.ker f χ m) :
    Data W f χ where
  base := base
  nz := nz
  nonunit := nonunit
  sim := sim
  inv := inv
  inj := inj
  I := ν.range
  finiteI := Fintype.ofFinite _
  quotient := ν.rangeRestrict
  onto := ν.rangeRestrict_surjective
  continuous := fun g => (cont g).mono fun _ e => Subtype.ext e
  layers m := by rw [MonoidHom.ker_rangeRestrict]; exact layers m

end Selmer.WeilLocal

#print axioms Selmer.WeilLocal.cofinal
#print axioms Selmer.WeilLocal.power_torsion
#print axioms Selmer.WeilLocal.project_spec
#print axioms Selmer.WeilLocal.powerLayer
#print axioms Selmer.WeilLocal.Data.ofCharacter
