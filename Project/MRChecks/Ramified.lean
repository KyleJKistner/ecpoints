import MRChecks.Residual
import Mathlib.Algebra.Group.Action.Defs

/-!
# Exact sequence at a prime with nontrivial inertial character

Let D → Q be a surjective equivariant homomorphism with kernel H. The
finite inverse image at a ramified prime consists of H-valued cocycles that
are coboundaries in D, modulo coboundaries from H. Embed these classes
in the quotient of the D-valued cochains by the latter coboundaries.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Ramified

open AddMonoidHom

variable (G : Type) [Group G] {D Q : Type} [AddCommGroup D] [AddCommGroup Q]
    [DistribMulAction G D] [DistribMulAction G Q]

def boundary (D : Type) [AddCommGroup D] [DistribMulAction G D] : D →+ (G → D) where
  toFun := fun d g => g • d - d
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp only [smul_add, Pi.add_apply]; abel

def fixed (D : Type) [AddCommGroup D] [DistribMulAction G D] := (boundary G D).ker

theorem fixed_iff (d : D) : d ∈ fixed G D ↔ ∀ g : G, g • d = d := by
  change (fun g : G => g • d - d) = (0 : G → D) ↔ _
  simp [funext_iff,sub_eq_zero]

variable (φ : D →+ Q)

def liftClass : D →+ ((G → D) ⧸ φ.ker.map (boundary G D)) :=
  (QuotientAddGroup.mk' _).comp (boundary G D)

omit [DistribMulAction G Q] in
theorem trivial (d : D) :
    liftClass G φ d = 0 ↔ ∃ t ∈ φ.ker, boundary G D t = boundary G D d := by
  change boundary G D d ∈ (QuotientAddGroup.mk' (φ.ker.map (boundary G D))).ker ↔ _
  rw [QuotientAddGroup.ker_mk']
  rfl

omit [DistribMulAction G Q] in
theorem same {x y : D} (h : φ x = φ y) :
    liftClass G φ x = liftClass G φ y := by
  rw [← sub_eq_zero,← map_sub,trivial]
  exact ⟨x-y,show φ (x-y) = 0 by rw [map_sub,h,sub_self],rfl⟩

variable (eqv : ∀ (g : G) (d : D), φ (g • d) = g • φ d)
    (onto : Function.Surjective φ)

def onFixed (eqv : ∀ (g : G) (d : D), φ (g • d) = g • φ d) : fixed G D →+ fixed G Q where
  toFun := fun x => ⟨φ x.val, (fixed_iff G _).mpr (fun g => by
    rw [← eqv,(fixed_iff G _).mp x.property g])⟩
  map_zero' := Subtype.ext (map_zero φ)
  map_add' := fun _ _ => Subtype.ext (map_add φ _ _)

def connect (onto : Function.Surjective φ) :
    fixed G Q →+ ((G → D) ⧸ φ.ker.map (boundary G D)) where
  toFun := fun q => liftClass G φ ((onto q.val).choose)
  map_zero' := by
    rw [← map_zero (liftClass G φ)]
    apply same
    rw [Classical.choose_spec (onto _),map_zero]
    rfl
  map_add' := by
    intro x y
    rw [← map_add (liftClass G φ)]
    apply same
    rw [Classical.choose_spec (onto _),map_add,Classical.choose_spec (onto _),
      Classical.choose_spec (onto _)]
    rfl

theorem at_lift (onto : Function.Surjective φ) (q : fixed G Q) (d : D) (hd : φ d = q.val) :
    connect G φ onto q = liftClass G φ d :=
  same G φ ((Classical.choose_spec (onto q.val)).trans hd.symm)

/-- The class of each lift has values in the kernel before passage to the
quotient, precisely when the image of the primitive is fixed. -/
theorem lands (eqv : ∀ (g : G) (d : D), φ (g • d) = g • φ d) (d : D) :
    φ d ∈ fixed G Q ↔ ∀ g, boundary G D d g ∈ φ.ker := by
  rw [fixed_iff]
  simp only [boundary,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mem_ker,map_sub,eqv,sub_eq_zero]

theorem image (eqv : ∀ (g : G) (d : D), φ (g • d) = g • φ d)
    (onto : Function.Surjective φ) (u : (G → D) ⧸ φ.ker.map (boundary G D)) :
    u ∈ (connect G φ onto).range ↔
      ∃ d : D, (∀ g, boundary G D d g ∈ φ.ker) ∧ liftClass G φ d = u := by
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨d,hd⟩ := onto q.val
    exact ⟨d,(lands G φ eqv d).mp (hd.symm ▸ q.property),(at_lift G φ onto q d hd).symm⟩
  · rintro ⟨d,hd,rfl⟩
    exact ⟨⟨φ d,(lands G φ eqv d).mpr hd⟩,at_lift G φ onto _ d rfl⟩

include eqv onto in
theorem exactness : (connect G φ onto).ker = (onFixed G φ eqv).range := by
  ext q
  constructor
  · intro hq
    obtain ⟨d,hd⟩ := onto q.val
    have h : liftClass G φ d = 0 := (at_lift G φ onto q d hd).symm.trans hq
    obtain ⟨t,ht,he⟩ := (trivial G φ d).mp h
    have local_fixed : d - t ∈ fixed G D := by
      change boundary G D (d-t) = 0
      rw [map_sub,he,sub_self]
    refine ⟨⟨d-t,local_fixed⟩,Subtype.ext ?_⟩
    change φ (d-t) = q.val
    rw [map_sub,mem_ker.mp ht,sub_zero,hd]
  · rintro ⟨d,rfl⟩
    rw [mem_ker,at_lift G φ onto _ d.val rfl,trivial]
    exact ⟨0,φ.ker.zero_mem,(map_zero _).trans (show boundary G D d.val = 0 from d.property).symm⟩

include eqv onto in
theorem ratio :
    Nat.card (connect G φ onto).range * Nat.card (fixed G D) =
      Nat.card (fixed G Q) * Nat.card (onFixed G φ eqv).ker := by
  rw [Residual.count_map (onFixed G φ eqv),Residual.count_map (connect G φ onto),
    exactness G φ eqv onto,mul_assoc]

end MRChecks.Ramified
#print axioms MRChecks.Ramified.image
#print axioms MRChecks.Ramified.ratio
