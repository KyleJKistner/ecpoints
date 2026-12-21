import Selmer.GeoInfinite
/-!
# The primary part of geometric points

Put the integral scalar action on the union of the finite geometric
kernels. Moving two representatives to the sum of their indices suffices
for independence. The ambient points only carry an additive group.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Tower
open Primitive KummerControl
variable {G A R T : Type*} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] {π : R} {M : G →* AddMonoid.End A}
  {L : G →* Module.End R T} {N : G → Filter G}
  {W : Tower π L N M} (c : W.Compatible)

include c in
theorem raise_index (n m : ℕ) (x : T) : W.t (n+m) (π ^ m • x) = W.t n x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_smul,← Nat.add_assoc,W.shift c,ih]

def primaryGroup : AddSubgroup A where
  carrier := {a | ∃ n x, W.t n x = a}
  zero_mem' := ⟨0,0,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨n,x,rfl⟩ ⟨m,y,rfl⟩
    refine ⟨n+m,π ^ m • x + π ^ n • y,?_⟩
    rw [map_add,raise_index c,Nat.add_comm n m,raise_index c]
  neg_mem' := by
    rintro _ ⟨n,x,rfl⟩
    exact ⟨n,-x,map_neg _ _⟩

def pointAt (n : ℕ) : T →+ primaryGroup c where
  toFun x := ⟨W.t n x,n,x,rfl⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

theorem represent (a : primaryGroup c) : ∃ n x, pointAt c n x = a := by
  obtain ⟨n,x,h⟩ := a.property
  exact ⟨n,x,Subtype.ext h⟩

theorem same_level (a b : primaryGroup c) :
    ∃ n x y, pointAt c n x = a ∧ pointAt c n y = b := by
  obtain ⟨n,x,rfl⟩ := represent c a
  obtain ⟨m,y,rfl⟩ := represent c b
  refine ⟨n+m,π ^ m • x,π ^ n • y,Subtype.ext (raise_index c n m x),?_⟩
  rw [Nat.add_comm n m]
  exact Subtype.ext (raise_index c m n y)

theorem scale_well_defined (r : R) (n m : ℕ) (x y : T)
    (eq : pointAt c n x = pointAt c m y) : pointAt c n (r • x) = pointAt c m (r • y) := by
  have h : W.t (n+m) (π ^ m • x - π ^ n • y) = 0 := by
    rw [map_sub,raise_index c,Nat.add_comm n m,raise_index c]
    exact sub_eq_zero.mpr (congrArg Subtype.val eq)
  obtain ⟨z,hz⟩ := (W.kernel _ _).mp h
  have h' := (W.kernel (n+m) (π ^ m • (r • x) - π ^ n • (r • y))).mpr
    ⟨r • z,by rw [smul_comm (π ^ m),smul_comm (π ^ n),← smul_sub,hz,smul_comm]⟩
  rw [map_sub,raise_index c,Nat.add_comm n m,raise_index c] at h'
  exact Subtype.ext (sub_eq_zero.mp h')

instance scalarAction : SMul R (primaryGroup c) :=
  ⟨fun r a => pointAt c (represent c a).choose (r • (represent c a).choose_spec.choose)⟩

theorem scalar_at (r : R) (n : ℕ) (x : T) :
    r • pointAt c n x = pointAt c n (r • x) :=
  scale_well_defined c r _ _ _ _ (represent c (pointAt c n x)).choose_spec.choose_spec

instance primaryModule : Module R (primaryGroup c) where
  one_smul a := by obtain ⟨n,x,rfl⟩ := represent c a; rw [scalar_at,one_smul]
  mul_smul r s a := by
    obtain ⟨n,x,rfl⟩ := represent c a
    rw [scalar_at,scalar_at,scalar_at,mul_smul]
  smul_zero r := by
    rw [← map_zero (pointAt c 0),scalar_at,smul_zero]
  smul_add r a b := by
    obtain ⟨n,x,y,rfl,rfl⟩ := same_level c a b
    rw [← map_add,scalar_at,scalar_at,scalar_at,smul_add,map_add]
  add_smul r s a := by
    obtain ⟨n,x,rfl⟩ := represent c a
    rw [scalar_at,scalar_at,scalar_at,add_smul,map_add]
  zero_smul a := by
    obtain ⟨n,x,rfl⟩ := represent c a
    rw [scalar_at,zero_smul,map_zero]

theorem scalar_phi (a : primaryGroup c) : (π • a).val = W.φ a.val := by
  obtain ⟨n,x,rfl⟩ := represent c a
  rw [scalar_at]
  exact c n x

theorem scalar_pow (a : primaryGroup c) (n : ℕ) : (π ^ n • a).val = (W.φ ^ n) a.val := by
  induction n with
  | zero => rw [pow_zero,one_smul,pow_zero]; rfl
  | succ n ih => rw [pow_succ',mul_smul,scalar_phi,ih,pow_succ']; rfl

theorem primary (a : primaryGroup c) : ∃ n : ℕ, π ^ n • a = 0 := by
  obtain ⟨n,x,rfl⟩ := represent c a
  refine ⟨n,Subtype.ext ?_⟩
  rw [scalar_pow]
  exact W.killed n x

end Selmer.KummerPreimage.Tower

#print axioms Selmer.KummerPreimage.Tower.primaryModule
#print axioms Selmer.KummerPreimage.Tower.primary
