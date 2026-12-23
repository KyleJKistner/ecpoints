import MRField.Release.QAInterpInertia

/-! Fixed finite shifts obtained from the two recorded inertia residues.
With the host convention for translation, false has scalar ζ⁻¹ on a
normalized mark and true has scalar ζ. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace QAInterp
open MRField MRField.Orbit MRChecks.Power
open OAI.NumberTheory.Transcendence.Arith.CFT
open scoped Classical
variable {p t : ℕ} [hp : Fact p.Prime]

theorem scalar_gen (p t : ℕ) [Fact p.Prime] :
    scalar p t (generator (p^(t+1))) = Coeff.z p t :=
  (exp_unique (generator _) 1 (pow_one _)).trans (pow_one _)

theorem digit_gen (p t : ℕ) [Fact p.Prime] :
    digit (p := p) (t := t) (generator (p^(t+1))) = 1 := by
  apply mul_left_cancel₀ (pi_ne_zero p t)
  apply add_left_cancel (a := (1 : Coeff.O p t))
  rw [digit_eq,scalar_gen,mul_one,Coeff.pi,add_sub_cancel]

theorem digit_gen_inv (p t : ℕ) [Fact p.Prime] :
    digit (p := p) (t := t) (generator (p^(t+1)))⁻¹ * (-Coeff.z p t) = 1 := by
  let a : Indices p t := generator _
  have e : scalar p t a⁻¹ * Coeff.z p t = 1 := by
    rw [← scalar_gen,← map_mul,show a = _ from rfl,inv_mul_cancel,map_one]
  rw [← digit_eq] at e
  apply mul_left_cancel₀ (pi_ne_zero p t)
  change Coeff.pi p t * (digit a⁻¹ * -Coeff.z p t) = _
  calc
    _ = Coeff.z p t - (1 + Coeff.pi p t * digit a⁻¹) * Coeff.z p t := by ring
    _ = _ := by rw [e,mul_one]; rfl

def multiplier (p t : ℕ) [Fact p.Prime] (b : Bool) : Coeff.O p t :=
  if b then 1 else -Coeff.z p t

theorem digit_multiplier (p t : ℕ) [Fact p.Prime] (b : Bool) :
    digit (actSign p t b (generator (p^(t+1)))) * multiplier p t b = 1 := by
  cases b
  · exact digit_gen_inv p t
  change digit ((generator (p^(t+1)) : Indices p t)⁻¹)⁻¹ * (1 : Coeff.O p t) = 1
  rw [inv_inv,digit_gen,mul_one]

section
variable {R T : Type} [CommRing R] [AddCommGroup T] [Module R T]
  {π : R} {n : ℕ}

def representative (x : Dig π n T) : T :=
  Function.surjInv (Submodule.Quotient.mk_surjective _) x

theorem represented (x : Dig π n T) :
    (Submodule.Quotient.mk (representative x) : Dig π n T) = x :=
  Function.surjInv_eq (Submodule.Quotient.mk_surjective _) _

def truncate (q : ℕ) (x : Dig π n T) : Dig π q T :=
  Submodule.Quotient.mk (representative x)

theorem truncate_eq {q : ℕ} (hq : q ≤ n) (x : T) (w : Dig π n T)
    (h : Submodule.Quotient.mk x = w) :
    x - representative (truncate q w) ∈ multiples π q T := by
  apply (Submodule.Quotient.eq _).mp
  rw [represented]
  exact (Submodule.Quotient.eq _).mpr
    (weaken π hq ((Submodule.Quotient.eq _).mp (h.trans (represented w).symm)))

abbrev ShiftCode (π : R) (q : ℕ) (T : Type) [AddCommGroup T] [Module R T] :=
  Bool → Dig π q T

theorem codes_finite (π : R) [Finite (Dig π 1 T)] (q : ℕ) :
    Finite (ShiftCode π q T) := by
  have := finite_digits (T := T) π q
  infer_instance

end
variable {T : Type} [AddCommGroup T] [Module (Coeff.O p t) T] {q n l d : ℕ}

def shifts (w : ShiftCode (Coeff.pi p t) q T) (b : Bool) : T :=
  multiplier p t b • representative (w b)

theorem shifts_finite [Finite (Dig (Coeff.pi p t) 1 T)] (q : ℕ) :
    (Set.range (shifts (p := p) (t := t) (q := q) (T := T))).Finite := by
  have := codes_finite (T := T) (Coeff.pi p t) q
  exact Set.finite_range _

theorem shifts_eq (w : ShiftCode (Coeff.pi p t) q T) (b : Bool) :
    digit (actSign p t b (generator (p^(t+1)))) • shifts w b = representative (w b) := by
  rw [shifts,← mul_smul,digit_multiplier,one_smul]

variable {k : Type} [Field k] [NumberField k] {A : SAV.AbVar k}

def code (q : ℕ) (color : Paired A p t n l d) (i : Fin l) :
    ShiftCode (Coeff.pi p t) q (Trace A p t) :=
  fun b => truncate q ((color b).1 i)

omit [NumberField k] in
theorem code_good (hq : q ≤ n) (color : Paired A p t n l d)
    (i : Fin l) (b : Bool) (x : Trace A p t)
    (hx : Submodule.Quotient.mk x = (color b).1 i) :
    x - digit (actSign p t b (generator (p^(t+1)))) • shifts (code q color i) b ∈
      multiples (Coeff.pi p t) q (Trace A p t) := by
  rw [shifts_eq]
  exact truncate_eq hq x _ hx

theorem trace_shifts_finite (A : SAV.AbVar k) (p t q : ℕ) [Fact p.Prime] :
    (Set.range (shifts (p := p) (t := t) (q := q) (T := Trace A p t))).Finite := by
  have := finite_one A p t
  exact shifts_finite q

end QAInterp
#print axioms QAInterp.digit_multiplier
#print axioms QAInterp.shifts_eq
#print axioms QAInterp.code_good
#print axioms QAInterp.trace_shifts_finite
