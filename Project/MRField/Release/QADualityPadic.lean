import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The central p-adic action on an arbitrary primary component

Only ordinary integer multiplication is used on the ambient group.
The representative at precision n is the same for all points killed
by p^n, including points of smaller order.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace QADuality.Scalars
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M]
local notation "X" => AddCommGroup.primaryComponent M p

omit hp in
theorem killed (x : X) : ∃ n : ℕ, p^n • x = 0 := by
  obtain ⟨n,e⟩ := AddCommGroup.mem_primaryComponent.mp x.property
  exact ⟨n,Subtype.ext e⟩

omit [Fact p.Prime] in
theorem higher {n m : ℕ} (h : n ≤ m) {x : M} (hx : p^n • x = 0) : p^m • x = 0 := by
  obtain ⟨a,e⟩ := pow_dvd_pow p h
  rw [e,mul_comm,mul_smul,hx,smul_zero]

omit hp in
theorem by_residue {n a b : ℕ} {x : M} (hx : p^n • x = 0)
    (e : (a : ZMod (p^n)) = (b : ZMod (p^n))) : a • x = b • x := by
  apply nsmul_eq_nsmul_iff_modEq.mpr
  exact ((ZMod.natCast_eq_natCast_iff ..).mp e).of_dvd
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)

def repr (z : ℤ_[p]) (n : ℕ) := (PadicInt.toZModPow n z).val

theorem read (z : ℤ_[p]) (n : ℕ) : (repr z n : ZMod (p^n)) = PadicInt.toZModPow n z :=
  ZMod.natCast_zmod_val _

theorem agree (z : ℤ_[p]) {n m : ℕ} (h : n ≤ m) {x : M} (hx : p^n • x = 0) :
    repr z m • x = repr z n • x := by
  apply by_residue hx
  rw [read z n,← ZMod.cast_natCast (pow_dvd_pow p h) (repr z m),read,PadicInt.cast_toZModPow _ _ h]

def value (z : ℤ_[p]) (x : X) : X := repr z (killed x).choose • x

theorem value_eq (z : ℤ_[p]) (x : X) {n : ℕ} (hx : p^n • x = 0) :
    value z x = repr z n • x := by
  unfold value
  rcases le_total n (killed x).choose with h|h
  · exact agree z h hx
  · exact (agree z h (killed x).choose_spec).symm

def op (z : ℤ_[p]) : AddMonoid.End X :=
  AddMonoidHom.mk' (value z) (fun x y => by
    obtain ⟨a,ha⟩ := killed x
    obtain ⟨b,hb⟩ := killed y
    have hx := higher (Nat.le_add_right a b) ha
    have hy := higher (Nat.le_add_left b a) hb
    have he : p^(a+b) • (x+y) = 0 := by rw [smul_add,hx,hy,add_zero]
    rw [value_eq z _ he,value_eq z _ hx,value_eq z _ hy,smul_add])

theorem on_level (z : ℤ_[p]) (x : X) {n : ℕ} (hx : p^n • x = 0) :
    op z x = repr z n • x := value_eq z x hx

def action (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] :
    ℤ_[p] →+* AddMonoid.End (AddCommGroup.primaryComponent M p) where
  toFun := op
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨n,hx⟩ := killed x
    change op (0 : ℤ_[p]) x = 0
    rw [on_level _ _ hx]
    exact (by_residue (b := 0) hx (by rw [read,map_zero,Nat.cast_zero])).trans (zero_smul _ x)
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨n,hx⟩ := killed x
    change op (1 : ℤ_[p]) x = x
    rw [on_level _ _ hx]
    exact (by_residue (b := 1) hx (by rw [read,map_one,Nat.cast_one])).trans (one_smul _ x)
  map_add' z w := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨n,hx⟩ := killed x
    change op (z+w) x = op z x + op w x
    rw [on_level _ _ hx,on_level _ _ hx,on_level _ _ hx,← add_smul]
    exact by_residue hx (by rw [Nat.cast_add,read,read,read,map_add])
  map_mul' z w := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨n,hx⟩ := killed x
    have hw : p^n • op w x = 0 := by rw [← map_nsmul,hx,map_zero]
    change op (z*w) x = op z (op w x)
    rw [on_level _ _ hx,on_level _ _ hw,on_level _ _ hx,← mul_smul]
    exact by_residue hx (by rw [Nat.cast_mul,read,read,read,map_mul])

theorem central (z : ℤ_[p]) (u : AddMonoid.End X) : Commute (action p M z) u := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨n,hx⟩ := killed x
  have hu : p^n • u x = 0 := by rw [← map_nsmul,hx,map_zero]
  change op z (u x) = u (op z x)
  rw [on_level _ _ hu,on_level _ _ hx,map_nsmul]

end QADuality.Scalars
#print axioms QADuality.Scalars.action
#print axioms QADuality.Scalars.on_level
#print axioms QADuality.Scalars.central
