import MRField.Release.QACornerThread

/-!
# Realizing a full parameter tower

The carrier is an existing submodule of sequences. In particular the
criterion applies to the grid's trace-zero tower without changing its
scalar structure.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QACorner
open MRField MRChecks.Power
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (π : R) (D : AddMonoid.End M) (T : Submodule R (ℕ → M))

structure Limit : Prop where
  scalar : ∀ x : M, π • x = D x
  shape : ∀ x : ℕ → M, x ∈ T ↔ x 0 = 0 ∧ ∀ n, π • x (n+1) = x n
  onto : Function.Surjective D

namespace Limit
variable {π D T} (a : Limit π D T)

include a in
theorem shift (x : T) (i j : ℕ) : π^j • x.val (i+j) = x.val i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ π,mul_smul,← Nat.add_assoc,((a.shape _).mp x.property).2,ih]

include a in
theorem kernel (n : ℕ) (x : T) (hx : x.val n = 0) : x ∈ multiples π n (↥T) := by
  let y : T := ⟨fun i => x.val (i+n),(a.shape _).mpr ⟨by simpa using hx,by
    intro i
    rw [show i+1+n = i+n+1 by omega]
    exact ((a.shape _).mp x.property).2 _⟩⟩
  exact ⟨y,Subtype.ext (funext fun i => (a.shift x i n).symm)⟩

include a in
theorem at_level (n : ℕ) (y : M) (hy : (D^n) y = 0) : ∃ x : T, x.val n = y := by
  have step (j : ℕ) (u : M) (_ : u ∈ (⊤ : AddSubgroup M)) (_ : (D^j) u = 0) :
      ∃ v ∈ (⊤ : AddSubgroup M), D v = u := by
    obtain ⟨v,hv⟩ := a.onto u
    exact ⟨v,trivial,hv⟩
  obtain ⟨f,hf,eq,_,last⟩ := thread D ⊤ (fun _ _ => trivial) step (by trivial) hy
  exact ⟨⟨f,(a.shape f).mpr ⟨hf,fun i => (a.scalar _).trans (eq i)⟩⟩,last⟩

def readings : Readings π (↥T) D where
  value n := { toFun := fun u => u.val n, map_zero' := rfl, map_add' := fun _ _ => rfl }
  zero x := ((a.shape _).mp x.property).1
  step _ _ := a.scalar _
  down n x := (a.scalar _).symm.trans (((a.shape _).mp x.property).2 n)
  kernel := a.kernel
  onto := a.at_level

theorem complete : a.readings.Complete := by
  intro f hf e
  exact ⟨⟨f,(a.shape f).mpr ⟨hf,fun i => (a.scalar _).trans (e i)⟩⟩,fun _ => rfl⟩

theorem separate (x y : T) (h : ∀ i, a.readings.value i x = a.readings.value i y) :
    x = y := Subtype.ext (funext h)

end Limit
end QACorner
#print axioms QACorner.Limit.kernel
#print axioms QACorner.Limit.at_level
#print axioms QACorner.Limit.readings
#print axioms QACorner.Limit.complete
#print axioms QACorner.Limit.separate
