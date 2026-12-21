import Selmer.WildPoints

/-!
# Ordinary control for the geometric division tower

A single positive-level identification supplies the first kernel of the
geometric isogeny and its divisibility on D. We construct the residual
coefficient sequence from the level-one lattice quotient. The infinite
submodule below is defined independently by geometric principality.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Wild
open Filter KummerControl ContinuousFibre FibreSubgroup Module

variable {G R D A T : Type*} [Group G] [CommRing R] [AddCommGroup D] [Module R D]
  [AddCommGroup A] [AddCommGroup T] [Module R T]
  {J : G →* Module.End R D} {M : G →* AddMonoid.End A}
  {L : G →* Module.End R T} {N : G → Filter G} {π : R} {E : Embedding J M}
  {Y : Tower π L N M} (P : Y.Points E)
  {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V] {m : ℕ}
  {f : R →+* S} {L' : G →* Module.End S V}
  (Q : Level π m L L') (X : GlobalTorsion.Sequence f (π ^ m) L' J)
  (identify : ∀ t, Y.t m t = E.i (X.i (Q.p t))) (hm : 0 < m)

/-- Restrict the division tower to one geometric isogeny. -/
def division : Division π N E where
  φ := Y.φ
  onto := Y.surj
  commute := Y.commute
  orbit := Y.orbit
  scalar x := (P.scalar x).symm
  kernel x hx := P.divide_point Q X identify hm x 0 (by rw [hx,map_zero])
  primary := P.primary

include X hm in
theorem divides (y : D) : ∃ z, π • z = y := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨z,hz⟩ := X.divide y
  rw [pow_succ',mul_smul] at hz
  exact ⟨_,hz⟩

variable {k V₀ : Type*} [Field k] [AddCommGroup V₀] [Module k V₀] [Nontrivial V₀]
  {L₀ : G →* Module.End k V₀} (Q₀ : Level π 1 L L₀)

theorem residue_zero : Q₀.ρ π = 0 := by
  obtain ⟨x,hx⟩ := exists_ne (0 : V₀)
  obtain ⟨t,rfl⟩ := Q₀.onto x
  have e := Q₀.killed t
  rw [pow_one,Q₀.smul] at e
  exact (smul_eq_zero.mp e).resolve_right hx

include P Q₀ in
theorem residue_prime : Function.Surjective (Int.cast : ℤ → k) := by
  intro a
  obtain ⟨r,rfl⟩ := Q₀.surj a
  obtain ⟨i,s,rfl⟩ := P.digits r
  exact ⟨i,by rw [map_add,map_mul,map_intCast,residue_zero Q₀,zero_mul,add_zero]⟩

include P identify hm in
/-- Recover the residual sequence from the geometric division tower,
including the scalar action over the residue field. -/
theorem residual_exists :
    ∃ Z : GlobalTorsion.Sequence Q₀.ρ π L₀ J, ∀ t, Y.t 1 t = E.i (Z.i (Q₀.p t)) := by
  let F := division P Q X identify hm
  have lift (x : V₀) : ∃ z, ∀ t, Q₀.p t = x → E.i z = Y.t 1 t := by
    obtain ⟨u,rfl⟩ := Q₀.onto x
    have h := Y.killed 1 u
    rw [pow_one] at h
    obtain ⟨z,hz⟩ := F.kernel _ h
    refine ⟨z,fun t ht => ?_⟩
    rw [hz,← sub_eq_zero,← map_sub,Y.kernel,← Q₀.kernel,map_sub,ht,sub_self]
  choose j hj using lift
  have eq (t : T) : E.i (j (Q₀.p t)) = Y.t 1 t := hj _ _ rfl
  let i : V₀ →+ D :=
    { toFun := j
      map_zero' := E.injective (by rw [← map_zero Q₀.p,eq,map_zero,map_zero])
      map_add' := by
        intro x y
        obtain ⟨t,rfl⟩ := Q₀.onto x
        obtain ⟨u,rfl⟩ := Q₀.onto y
        apply E.injective
        rw [← map_add,eq,map_add,map_add,eq,eq] }
  have ei (t : T) : E.i (i (Q₀.p t)) = Y.t 1 t := eq t
  have killed (x : V₀) : π • i x = 0 := by
    obtain ⟨t,rfl⟩ := Q₀.onto x
    have h := Y.killed 1 t
    rw [pow_one] at h
    apply E.injective
    rw [P.scalar,ei,h,map_zero]
  refine ⟨⟨i,?_,?_,?_,?_,divides X hm⟩,fun t => (ei t).symm⟩
  · apply (injective_iff_map_eq_zero i).mpr
    intro x
    obtain ⟨t,rfl⟩ := Q₀.onto x
    intro h
    rw [Q₀.kernel,← Y.kernel,← ei,h,map_zero]
  · intro g x
    obtain ⟨t,rfl⟩ := Q₀.onto x
    apply E.injective
    rw [← Q₀.act,ei,Y.act,E.act,ei]
  · intro r x
    obtain ⟨n,s,rfl⟩ := P.digits r
    rw [map_add,map_mul,residue_zero Q₀,zero_mul,add_zero,map_intCast,
      Int.cast_smul_eq_zsmul,map_zsmul,add_smul,Int.cast_smul_eq_zsmul,
      mul_smul,smul_comm π,killed,smul_zero,add_zero]
  · intro x
    constructor
    · intro h
      have kill : (Y.φ ^ 1) (E.i x) = 0 := by rw [pow_one,← P.scalar,h,map_zero]
      obtain ⟨t,ht⟩ := Y.onto_torsion 1 _ kill
      exact ⟨Q₀.p t,E.injective ((ei t).trans ht)⟩
    · rintro ⟨y,rfl⟩
      exact killed y

def residual : GlobalTorsion.Sequence Q₀.ρ π L₀ J :=
  (residual_exists P Q X identify hm Q₀).choose

theorem identify_residual (t : T) :
    Y.t 1 t = E.i ((residual P Q X identify hm Q₀).i (Q₀.p t)) :=
  (residual_exists P Q X identify hm Q₀).choose_spec t

variable {B : Type*} [AddCommGroup B] {H : Subgroup G} [H.Normal]
  {W : Submodule R D} (C : Reduction (division P Q X identify hm) H B W)
  [Finite V₀] [Finite V] (q : Function.Surjective f)
  (mul : MulCont N) (comp : Compact N)
  {p : ℕ} (hp : Irreducible p) (lat : LatticeAt p (rational M)) (cyc : (Y.φ + 1) ^ p = 1)
  (dim : finrank k (PositiveH1 (C.positive (residual P Q X identify hm Q₀) Q₀.surj mul)) = 1)

include comp hp lat cyc dim in
/-- Ordinary control for the independently constructed infinite Kummer
submodule of the tower. No Kummer comparison is an input. -/
theorem tower_ordinary : Ordinary X (C.positive X q mul) P.infinite :=
  C.ordinary (residual P Q X identify hm Q₀) Q₀.surj mul comp (residue_prime P Q₀)
    ((division P Q X identify hm).point hp lat cyc) dim X q P.infinite P.mem_infinite

include comp hp lat cyc dim in
/-- The finite ordinary condition is the reduction of the integral
geometric Kummer group for the same tower. -/
theorem tower_finite (x : H1 L' N) :
    x ∈ LinearMap.range (positiveMap (C.positive X q mul)) ↔
      ∃ z ∈ P.subgroup, Q.mapH N z = x :=
  ((Ordinary.comparisons X _ _ (tower_ordinary P Q X identify hm Q₀ C q mul comp hp lat cyc dim)).2 x).trans
    (P.reduction Q X identify x).symm

end Selmer.KummerPreimage.Wild

#print axioms Selmer.KummerPreimage.Wild.division
#print axioms Selmer.KummerPreimage.Wild.residue_prime
#print axioms Selmer.KummerPreimage.Wild.residual_exists
#print axioms Selmer.KummerPreimage.Wild.identify_residual
#print axioms Selmer.KummerPreimage.Wild.tower_ordinary
#print axioms Selmer.KummerPreimage.Wild.tower_finite
