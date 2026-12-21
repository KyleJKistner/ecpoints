import Bridge.KummerGood

/-!
# Uniform torsion representatives for local points modulo all p-powers

At a good place q away from p, put d equal to the p-adic valuation of
the order of the Frobenius-fixed special fibre. Every class of the local
points modulo p^m has a representative killed by p^d. This subgroup
already contains every rational point of p-power order. The same finite
subgroup therefore computes the quotients at every level.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6200
namespace ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Primitive Bar ContinuousFibre ResidualRows KummerPreimage
open WeierstrassCurve Function Filter Module
open ECPoints.Local
open scoped Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p

section Model
variable {q} {W : WeierstrassCurve ℤ_[q]}

def residueDepth (p : Nat.Primes) (W : WeierstrassCurve ℤ_[q]) : ℕ :=
  padicValNat p.val (Nat.card (residueFixed W))

/-- Fixed special-fibre points bound every p-power order at once. -/
theorem local_primary_killed (h : Hosts E W) [(shoal W).IsElliptic] (hne : q ≠ p)
    (n : ℕ) (x : localPoints E q) (hx : p.val ^ n • x = 0) :
    p.val ^ residueDepth p W • x = 0 := by
  obtain ⟨r,det,_,fr⟩ := local_reduction E h
  let u := rationalMap E q x
  have hu : p.val ^ n • u = 0 := by
    dsimp only [u]
    rw [← map_nsmul,hx,map_zero]
  have fix : localAction E q (frob q) u = u :=
    (rational_iff E q u).mp ⟨x,rfl⟩ _
  let v : residueFixed W := ⟨r u,(mem_residueFixed W _).mpr
    ((fr u).symm.trans (congrArg r fix))⟩
  have hv : p.val ^ n • v = 0 := by
    apply Subtype.ext
    change p.val ^ n • r u = 0
    rw [← map_nsmul,hu,map_zero]
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow p.property).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hv)
  have : Finite (residueFixed W) := finite_residueFixed W
  have hd : b ≤ residueDepth p W :=
    (padicValNat_dvd_iff_le Nat.card_pos.ne').mp (hb ▸ addOrderOf_dvd_natCard v)
  have hz : p.val ^ residueDepth p W • v = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (hb.symm ▸ Nat.pow_dvd_pow p.val hd)
  apply (localData E p q).inj
  rw [map_zero, map_nsmul]
  change p.val ^ residueDepth p W • u = 0
  apply det _ _ (residue_characteristic p hne n)
  · rw [smul_comm,hu,smul_zero]
  · rw [map_nsmul]
    exact congrArg Subtype.val hz

/-- Prime-to-q division plus a bounded Frobenius primitive gives a
uniform p-primary representative of each local congruence class. -/
theorem local_primary_representative (h : Hosts E W) [(shoal W).IsElliptic]
    (hne : q ≠ p) (m : ℕ) (x : localPoints E q) :
    ∃ z : localPoints E q, p.val ^ residueDepth p W • (x - p.val ^ m • z) = 0 := by
  let j := rationalMap E q
  let M := localAction E q
  obtain ⟨y,hy⟩ := (Reef.geometry.fibrous (spread E (QL q))).divide
    (pow_ne_zero m p.property.ne_zero) (j x)
  have fix (g : GLoc q) : M g (p.val ^ m • y) = p.val ^ m • y :=
    hy.symm ▸ (rational_iff E q (j x)).mp ⟨x,rfl⟩ g
  have hgood : Ramification.Good E q := ⟨W,h,inferInstance⟩
  have inertY (i : GLoc q) (hi : i ∈ inertia q) : M i y = y :=
    local_inertial_division E q hgood _ (residue_characteristic p hne m) i hi y (fix i)
  let a := fun g => M g y - y
  have kill : p.val ^ m • a (frob q) = 0 := by
    dsimp only [a]
    rw [smul_sub,← map_nsmul,fix,sub_self]
  obtain ⟨w,hw,ht⟩ := local_lang_bound E p h hne m _ kill
  have inertW := local_power_inertia E p q hne hgood _ w ht
  have lc : IsLocallyConstant a := (local_orbit E q y).comp (· - y)
  have crossed (g s : GLoc q) : a (g*s) = M g (a s) + a g := by
    have hM : M (g*s) y = M g (M s y) := by rw [map_mul]; rfl
    dsimp only [a]
    rw [hM,map_sub]
    abel
  have full := extend_primitive E q a lc crossed
    (fun i hi => sub_eq_zero.mpr (inertY i hi)) w inertW hw
  have rat : y - w ∈ j.range := by
    apply (rational_iff E q _).mpr
    intro g
    have hg : M g w - w = M g y - y := full g
    change M g (y-w) = _
    rw [map_sub,sub_eq_iff_eq_add'.mp hg]
    abel
  obtain ⟨z,hz⟩ := rat
  refine ⟨z,(localData E p q).inj ?_⟩
  change j (p.val ^ residueDepth p W • (x - p.val ^ m • z)) = j 0
  rw [map_zero,map_nsmul,map_sub,map_nsmul,hz,smul_sub (p.val ^ m) y w,hy,sub_sub_cancel,
    ← mul_smul,mul_comm,← pow_add]
  exact ht
end Model


/-- The group killed by one fixed power of p, independent of the quotient level. -/
abbrev localPrimary {q : Nat.Primes} (W : WeierstrassCurve ℤ_[q]) :=
  (nsmulAddMonoidHom (α := localPoints E q) (p.val ^ residueDepth p W)).ker

theorem finite_localPrimary {q : Nat.Primes} (W : WeierstrassCurve ℤ_[q]) :
    Finite (localPrimary E p W) := by
  let n := p.val ^ residueDepth p W
  let f : localPrimary E p W → Pull n (0 : localGeom E q) := fun x =>
    ⟨rationalMap E q x.val,by rw [← map_nsmul,show n • x.val = 0 from x.property,map_zero]⟩
  have : Finite (Pull n (0 : localGeom E q)) :=
    (Reef.geometry.fibrous _).finite (pow_ne_zero _ p.property.ne_zero) _
  exact Finite.of_injective f (fun _ _ he => Subtype.ext
    ((localData E p q).inj (congrArg Subtype.val he)))

/-- Quotient modulo a specified multiplication on an abelian group. -/
abbrev modPoints (A : Type) [AddCommGroup A] (n : ℕ) :=
  A ⧸ (nsmulAddMonoidHom (α := A) n).range

section Subgroup
variable {A : Type} [AddCommGroup A] (U : AddSubgroup A) (n : ℕ)

def subgroupQuotient : modPoints U n →+ modPoints A n :=
  QuotientAddGroup.map _ _ U.subtype (by
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩)

theorem subgroupQuotient_bijective
    (sat : ∀ t : A, n • t ∈ U → t ∈ U)
    (rep : ∀ t : A, ∃ x : A, t - n • x ∈ U) :
    Bijective (subgroupQuotient U n) := by
  let π := QuotientAddGroup.mk' (nsmulAddMonoidHom (α := A) n).range
  let ρ := QuotientAddGroup.mk' (nsmulAddMonoidHom (α := U) n).range
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u h
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    have hz : π x.val = 0 := h
    obtain ⟨y,hy⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
    have e : n • y = x.val := hy
    have hm : y ∈ U := sat y (e.symm ▸ x.property)
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨⟨y,hm⟩,Subtype.ext e⟩
  · intro u
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    obtain ⟨x,hx⟩ := rep t
    refine ⟨ρ ⟨_,hx⟩,?_⟩
    change π (t - n • x) = π t
    have z : π (n • x) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩
    rw [map_sub,z,sub_zero]
end Subgroup

/-- Inclusion of the single finite p-primary group induces an equivalence
on all quotients by powers of p. -/
def localPrimaryEquiv {q : Nat.Primes} {W : WeierstrassCurve ℤ_[q]}
    (h : Hosts E W) [(shoal W).IsElliptic] (hne : q ≠ p) (m : ℕ) :
    modPoints (localPrimary E p W) (p.val ^ m) ≃+ modPoints (localPoints E q) (p.val ^ m) :=
  AddEquiv.ofBijective (subgroupQuotient (localPrimary E p W) (p.val ^ m)) (by
    apply subgroupQuotient_bijective
    · intro t ht
      apply local_primary_killed E p h hne (residueDepth p W + m)
      rw [pow_add,mul_smul]
      exact ht
    · exact local_primary_representative E p h hne m)

/-- Concrete realization of the archive's Kummer space by a finite torsion quotient. -/
def localPrimaryKummer {q : Nat.Primes} {W : WeierstrassCurve ℤ_[q]}
    (h : Hosts E W) [(shoal W).IsElliptic] (hne : q ≠ p) :
    modPoints (localPrimary E p W) p.val ≃+ kummerSpace E p q := by
  have e := localPrimaryEquiv E p h hne 1
  rw [pow_one] at e
  exact e.trans (pointsEquiv E p q)

#print axioms local_primary_killed
#print axioms local_primary_representative
#print axioms finite_localPrimary
#print axioms subgroupQuotient_bijective
#print axioms localPrimaryEquiv
#print axioms localPrimaryKummer
end ECPoints.Curve
