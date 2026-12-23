import MRField.Release.QADualityPTate
import MRField.Release.QAInterpTate

/-!
# Comparing the parameter and p-power filtrations

Use every e-th level, compensating for the ramification unit at each
step. Recover all intervening levels, including the bottom level. Both
directions are defined on the original groups.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
namespace QADuality.Cofinal
open MRField Orbit QAInterp
open scoped Classical
variable {p a : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M]
local notation "e" => Coeff.e p a
local notation "R" => Coeff.O p a
local notation "π" => Coeff.pi p a
local notation "V" => Points p a M
local notation "Y" => Tate p a M

def unit (p a : ℕ) [Fact p.Prime] : (Coeff.O p a)ˣ := (Coeff.ramified p a).choose
local notation "u" => unit p a

theorem relation (x : V) : p • x = π^e • ((u).val • x) := by
  have h : π^e * (u).val = p := (Coeff.ramified p a).choose_spec
  rw [← mul_smul,h,Nat.cast_smul_eq_nsmul]

theorem jump (x : Y) (n b : ℕ) : π^b • x.val (n+b) = x.val n := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc n b 1,pow_succ π b,mul_smul,x.prop.2,ih]

def compress : Y →+ PTate p V where
  toFun x := ⟨fun n => ((u⁻¹).val^n) • x.val (e*n),by
    refine ⟨by simp [x.prop.1],fun n => ?_⟩
    dsimp only
    rw [relation,← mul_smul (u).val,pow_succ' (u⁻¹).val,← mul_assoc,Units.mul_inv,one_mul,
      smul_comm,Nat.mul_succ,jump]⟩
  map_zero' := PTate.ext fun n => smul_zero _
  map_add' x y := PTate.ext fun n => smul_add _ _ _

theorem compress_apply (x : Y) (n : ℕ) :
    (compress x).val n = ((u⁻¹).val^n) • x.val (e*n) := rfl

theorem recover (x : Y) (n : ℕ) :
    (u).val^n • (compress x).val n = x.val (e*n) := by
  rw [compress_apply,← mul_smul,← mul_pow,Units.mul_inv,one_pow,one_smul]

theorem large (n : ℕ) : n ≤ e*n := Nat.le_mul_of_pos_left n (Coeff.e_pos p a)

theorem injective : Function.Injective (compress (p := p) (a := a) (M := M)) := by
  intro x y h
  apply Subtype.ext
  funext n
  have eq := (recover x n).symm.trans ((congrArg (fun z : PTate p V => (u).val^n • z.val n) h).trans
    (recover y n))
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (large (p := p) (a := a) n)
  rw [hb] at eq
  exact (jump x n b).symm.trans ((congrArg (π^b • ·) eq).trans (jump y n b))

def candidate (z : PTate p V) (n i : ℕ) : V :=
  π^(e*i-n) • ((u).val^i • z.val i)

theorem candidate_succ (z : PTate p V) (n i : ℕ) (h : n ≤ e*i) :
    candidate z n (i+1) = candidate z n i := by
  have hi : e*(i+1)-n = (e*i-n)+e := by rw [Nat.mul_succ];omega
  unfold candidate
  rw [hi,pow_add π,mul_smul,pow_succ (u).val,mul_smul ((u).val^i),smul_comm (π^e) ((u).val^i),
    ← relation,z.prop.2]

theorem constant (z : PTate p V) (n : ℕ) {i j : ℕ} (lo : n ≤ e*i) (le : i ≤ j) :
    candidate z n j = candidate z n i := by
  induction le with
  | refl => rfl
  | @step j le ih => exact (candidate_succ z n j (lo.trans (Nat.mul_le_mul_left _ le))).trans ih

def extend (z : PTate p V) : Y :=
  ⟨fun n => candidate z n n,by
    refine ⟨by simp [candidate,z.prop.1],fun n => ?_⟩
    dsimp only
    rw [← constant z n (large n) (Nat.le_succ n)]
    have h := large (p := p) (a := a) (n+1)
    unfold candidate
    rw [← mul_smul,← pow_succ' π,show e*(n+1)-(n+1)+1 = e*(n+1)-n by omega]⟩

theorem compress_extend (z : PTate p V) : compress (extend z) = z := by
  apply PTate.ext
  intro n
  rw [compress_apply]
  change _ • candidate z (e*n) (e*n) = z.val n
  rw [constant z (e*n) (i := n) le_rfl (large n)]
  simp only [candidate,Nat.sub_self,pow_zero,one_smul]
  rw [← mul_smul,← mul_pow,Units.inv_mul,one_pow,one_smul]

def equiv : Y ≃+ PTate p V :=
  AddEquiv.ofBijective compress ⟨injective,fun z => ⟨extend z,compress_extend z⟩⟩
end QADuality.Cofinal
#print axioms QADuality.Cofinal.compress
#print axioms QADuality.Cofinal.injective
#print axioms QADuality.Cofinal.compress_extend
#print axioms QADuality.Cofinal.equiv
