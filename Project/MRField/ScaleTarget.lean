import MRField.Release.QACornerIntegral
import MRField.Release.ScoutLatMap

/-! # Integral realization of a quotient of the opposite parameter tower -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace MRField.FinitePair.Transfer
open QACorner MRChecks.Power MRScout.Lattice
open scoped Classical
variable {p t b : ℕ} [Fact p.Prime] {U M N : Type} [AddCommGroup U]
    [Module (Coeff.O p t) U] [AddCommGroup M] [AddCommGroup N]
    {D : AddMonoid.End M} {E : AddMonoid.End N}
    (q : QACorner.Readings (Coeff.pi p t) U D) (f : Scale D E b)
local notation "π" => Coeff.pi p t
local notation "O" => Coeff.O p t

def lattice : Submodule O U where
  carrier := {x | f.out (q.value b x) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [map_add,map_add,hx,hy,add_zero]
  smul_mem' := by
    let H := (f.out.comp (q.value b)).ker
    have act (x) (hx : x ∈ H) : π • x ∈ H := by
      change f.out (q.value b (π • x)) = 0
      change f.out (q.value b x) = 0 at hx
      rw [q.step,f.forward,hx,map_zero]
    exact fun c _ hx => QACorner.scalar_mem H act c hx

local notation "L" => lattice q f

theorem mem (x : U) : x ∈ L ↔ f.out (q.value b x) = 0 := Iff.rfl

theorem shifted (n d : ℕ) (x : U) :
    q.value (n+d) (π^d • x) = q.value n x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ' π,mul_smul,q.step,← Nat.add_assoc,q.down,ih]

theorem inside : multiples π b U ≤ L := by
  rintro _ ⟨y,rfl⟩
  have h := shifted q 0 b y
  rw [zero_add,q.zero] at h
  rw [mem,h,map_zero]

def move : U →ₗ[O] ↥L :=
  (π^b • LinearMap.id : Module.End O U).codRestrict L (fun x => inside q f ⟨x,rfl⟩)

theorem move_val (x : U) : (move q f x).val = π^b • x := rfl

def value (n : ℕ) : ↥L →+ N :=
  f.out.comp ((q.value (n+b)).comp (L).subtype.toAddMonoidHom)

theorem at_move (n : ℕ) (x : U) : value q f n (move q f x) = f.out (q.value n x) :=
  congrArg f.out (shifted q n b x)

variable (back : ∀ x, f.back (f.out x) = (D^b) x)

include back in
theorem kernel (n : ℕ) (x : L) (hx : value q f n x = 0) :
    x ∈ multiples π n (↥L) := by
  change f.out (q.value (n+b) x.val) = 0 at hx
  have h := back (q.value (n+b) x.val)
  rw [hx,map_zero,q.lower] at h
  obtain ⟨y,hy⟩ := q.kernel _ _ h.symm
  have hy' : y ∈ L := by
    rw [mem]
    rw [hy,Nat.add_comm n b,shifted] at hx
    exact hx
  exact ⟨⟨y,hy'⟩,Subtype.ext hy⟩

theorem onto (sur : Function.Surjective D) (n : ℕ) (x : N) (hx : (E^n) x = 0) :
    ∃ y, value q f n y = x := by
  obtain ⟨a,ha,ka⟩ := f.lift sur hx
  obtain ⟨y,hy⟩ := q.onto _ _ ka
  have hm : y ∈ L := by
    rw [mem,← q.lower b n,Nat.add_comm b n,hy,f.out_pow,ha,hx]
  exact ⟨⟨y,hm⟩,(congrArg f.out hy).trans ha⟩

def readings (sur : Function.Surjective D) : Readings π (↥L) E where
  value := value q f
  zero x := by
    change f.out (q.value (0+b) x.val) = 0
    rw [zero_add]
    exact x.prop
  step n x := (congrArg f.out (q.step (n+b) x.val)).trans (f.forward _)
  down n x := by
    change E (f.out (q.value (n+1+b) x.val)) = f.out (q.value (n+b) x.val)
    rw [← f.forward,show n+1+b = n+b+1 by omega,q.down]
  kernel := kernel q f back
  onto := onto q f sur

end MRField.FinitePair.Transfer
#print axioms MRField.FinitePair.Transfer.inside
#print axioms MRField.FinitePair.Transfer.kernel
#print axioms MRField.FinitePair.Transfer.readings
