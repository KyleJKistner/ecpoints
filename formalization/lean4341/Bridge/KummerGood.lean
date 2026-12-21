import Bridge.KummerReduction

/-!
# The geometric Kummer image at good reduction away from p

For a locally constant cocycle with p-primary values on geometric points,
principality is equivalent to vanishing on inertia. Specializing to the
residual module and using the exact archive quotient proves the equality
of the actual Kummer subspace and the unramified classes.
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

section Geometric
variable (a : GLoc q → localGeom E q)
  (lc : IsLocallyConstant a) (crossed : ∀ g h, a (g*h) = localAction E q g (a h) + a g)

omit [E.IsElliptic] in
include lc crossed in
/-- An inertia-fixed Frobenius primitive works simultaneously at every group element. -/
theorem extend_primitive (van : ∀ i ∈ inertia q, a i = 0)
    (y : localGeom E q) (fix : ∀ i ∈ inertia q, localAction E q i y = y)
    (fr : localAction E q (frob q) y - y = a (frob q)) :
    ∀ g, localAction E q g y - y = a g := by
  intro g
  have lp : IsLocallyConstant (fun h => localAction E q h y - y) :=
    (local_orbit E q y).comp (· - y)
  apply (northDegree q).extension lp lc _ g
  intro n i hi
  induction n with
  | zero => rw [pow_zero,one_mul,fix i hi,van i hi,sub_self]
  | succ n ih =>
    have hm (g h : GLoc q) : localAction E q (g*h) y =
        localAction E q g (localAction E q h y) := by rw [map_mul]; rfl
    rw [pow_succ',mul_assoc,crossed,← ih,← fr,hm,map_sub]
    abel

variable (hne : q ≠ p) (hq : Ramification.Good E q)

include lc crossed hne hq in
/-- The primitive of a p-primary unramified cocycle may itself be chosen
of p-power order. It suffices to control the Frobenius value. -/
theorem primary_primitive (van : ∀ i ∈ inertia q, a i = 0)
    (m : ℕ) (ht : p.val ^ m • a (frob q) = 0) :
    ∃ (y : localGeom E q) (n : ℕ), p.val ^ n • y = 0 ∧
      ∀ g, localAction E q g y - y = a g := by
  obtain ⟨y,fr,fix,n,hy⟩ := local_lang E p q hne hq m _ ht
  exact ⟨y,n,hy,extend_primitive E q a lc crossed van y fix fr⟩

include hne hq in
theorem principal_vanishes (m : ℕ) (ht : ∀ g, p.val ^ m • a g = 0)
    (pr : Principal (localAction E q) a) :
    ∀ i ∈ inertia q, a i = 0 := by
  obtain ⟨y,hy⟩ := pr
  intro i hi
  have e : localAction E q i y - y = a i := congrFun hy i
  have fix : localAction E q i (p.val ^ m • y) = p.val ^ m • y := by
    rw [map_nsmul, ← sub_eq_zero, ← smul_sub,e,ht]
  exact e.symm.trans (sub_eq_zero.mpr
    (local_inertial_division E q hq _ (residue_characteristic p hne m) i hi y fix))

include lc crossed hne hq in
/-- Geometric comparison valid at every finite p-power level. -/
theorem principal_iff_inertia (m : ℕ) (ht : ∀ g, p.val ^ m • a g = 0) :
    Principal (localAction E q) a ↔ ∀ i ∈ inertia q, a i = 0 := by
  refine ⟨principal_vanishes E p q a hne hq m ht, fun hv => ?_⟩
  obtain ⟨y,_,_,hy⟩ := primary_primitive E p q a lc crossed hne hq hv m (ht _)
  exact ⟨y,funext hy⟩

end Geometric

/-- For a good place away from p the criterion holds for every representative. -/
theorem kummer_iff_inertia (hne : q ≠ p) (hq : Ramification.Good E q)
    (a : placeCycles (localRep E p q) (𝓝)) :
    (placeBoundaries _ _).mkQ a ∈ kummerSpace E p q ↔
      ∀ i ∈ inertia q, a.val i = 0 := by
  let z := localEmbed E p q ∘ a.val
  have lc : IsLocallyConstant z :=
    ((IsLocallyConstant.iff_eventually_eq _).mpr a.property.1).comp (localEmbed E p q)
  have crossed (g h : GLoc q) : z (g*h) = localAction E q g (z h) + z g := by
    have e : localRep E p q g (a.val h) - a.val (g*h) + a.val g = 0 :=
      congrFun (congrFun (show d1 (localRep E p q) a.val = 0 from a.property.2) g) h
    rw [sub_add_eq_add_sub, sub_eq_zero] at e
    dsimp only [z,comp_apply]
    rw [← e,map_add,embed_action]
  have killed (g : GLoc q) : p.val ^ 1 • z g = 0 := by
    rw [pow_one]
    exact embed_killed E p q _
  rw [kummer_principal,principal_iff_inertia E p q z lc crossed hne hq 1 killed]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    map_eq_zero_iff _ (embed_injective E p q)

/-- Geometric Kummer classes equal the unramified local subgroup for every
coefficient prime distinct from the good place. -/
theorem kummer_eq_unramified (hne : q ≠ p) (hq : Ramification.Good E q) :
    kummerSpace E p q = unramifiedAt E p q := by
  ext x
  rw [mem_unramifiedAt]
  constructor
  · obtain ⟨a,rfl⟩ := (placeBoundaries (localRep E p q) (𝓝)).mkQ_surjective x
    exact fun h => ⟨a,(kummer_iff_inertia E p q hne hq a).mp h,rfl⟩
  · rintro ⟨a,h,rfl⟩
    exact (kummer_iff_inertia E p q hne hq a).mpr h


/-- One finite exceptional set works uniformly in all coefficient primes
distinct from the place. -/
theorem kummer_cofinite :
    ∀ᶠ s : Nat.Primes in cofinite, ∀ r : Nat.Primes, s ≠ r →
      kummerSpace E r s = unramifiedAt E r s := by
  filter_upwards [good_cofinite E] with s h r hn
  exact kummer_eq_unramified E r s hn h

/-- Rank statement with no local point-index assumption. -/
theorem kummer_fixed_good (hne : q ≠ p) (hq : Ramification.Good E q) :
    finrank k (kummerSpace E p q) =
      finrank k (Representation.invariants (localRep E p q)) := by
  rw [kummer_eq_unramified E p q hne hq,unramified_fixed]

/-- A consequence at good primes away from p, independent of the
general point-index argument. -/
theorem point_index_good (hne : q ≠ p) (hq : Ramification.Good E q) :
    PointIndex E p q := by
  rw [index_iff,kummer_fixed_good E p q hne hq]
  simp [hne]

theorem kummer_positive_good (hne : q ≠ p) (hq : Ramification.Good E q) :
    placeImage (localRep E p q) (𝓝) (unramifiedPositive E p q).u1 = kummerSpace E p q := by
  rw [kummer_eq_unramified E p q hne hq]
  exact unramified_image E p q

theorem kummer_isotropic_good (b : Coordinates p) (hne : q ≠ p) (hq : Ramification.Good E q)
    (x : classesAt E p q) (hx : x ∈ kummerSpace E p q)
    (y : classesAt E p q) (hy : y ∈ kummerSpace E p q) :
    localPairing E p q b x y = 0 := by
  rw [kummer_eq_unramified E p q hne hq] at hx hy
  exact unramified_isotropic E p q b x hx y hy

theorem kummer_perp_good (b : Coordinates p) (hp : 3 ≤ p.val)
    (hne : q ≠ p) (hq : Ramification.Good E q) (x : classesAt E p q) :
    x ∈ kummerSpace E p q ↔ ∀ y ∈ kummerSpace E p q, localPairing E p q b x y = 0 := by
  rw [kummer_eq_unramified E p q hne hq]
  exact unramified_perp E p q b hp hne.symm x

#print axioms extend_primitive
#print axioms primary_primitive
#print axioms principal_iff_inertia
#print axioms kummer_iff_inertia
#print axioms kummer_eq_unramified
#print axioms kummer_cofinite
#print axioms kummer_fixed_good
#print axioms point_index_good
#print axioms kummer_positive_good
#print axioms kummer_isotropic_good
#print axioms kummer_perp_good
end ECPoints.Curve
