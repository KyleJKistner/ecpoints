import MRField.Release.QADualityNormalize

/-!
# The finite levels of a projected trace tower

The image at level n is the full n-th kernel on the primary image,
which can be larger than the image of the n-th kernel. Division in the
image provides all higher lifts. These identifications respect reduction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 7800
namespace QADuality
open MRField Orbit SAV QAInterp MRChecks.Power MRScout.Lattice
open scoped Classical
variable {k : Type} [Field k] (A : SAV.AbVar k) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => GK k
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Change.fibre A p a k
local notation "X" => Tors A p a k
local notation "D" => Change.D A p a k
local notation "E" => param A p a k
local notation "R" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ρ" => QAInterp.rep (pointAction A k) p a
local notation "γ" => untwisted (pointAction A k) p a

theorem extendLevel {M : Type} [AddCommGroup M] (U : AddMonoid.End M)
    (h : Function.Surjective U) (n : ℕ) (x : level U n) :
    ∃ y : ℕ → M, y 0 = 0 ∧ y n = x.val ∧ ∀ i, U (y (i+1)) = y i := by
  obtain ⟨s,hs⟩ := h.hasRightInverse
  let y := fun i : ℕ => if i ≤ n then (U^(n-i)) x.val else s^[i-n] x.val
  have low (i : ℕ) (hi : i ≤ n) : y i = (U^(n-i)) x.val := ite_eq_left hi
  have hi (i : ℕ) (he : n ≤ i) : y i = s^[i-n] x.val := by
    rcases he.eq_or_lt with rfl|lt
    · rw [low _ le_rfl,Nat.sub_self,pow_zero]
      rfl
    · exact ite_eq_right (not_le.mpr lt)
  refine ⟨y,?_,?_,?_⟩
  · rw [low 0 (Nat.zero_le n),Nat.sub_zero]
    exact x.prop
  · rw [low _ le_rfl,Nat.sub_self,pow_zero]
    rfl
  · intro i
    by_cases h : i < n
    · rw [low (i+1) h,low i h.le,show n-i = n-(i+1)+1 by omega,pow_succ' U,end_mul]
    · rw [hi (i+1) (by omega),hi i (by omega),show i+1-n = i-n+1 by omega,
        Function.iterate_succ_apply',hs _]

namespace Piece
open QADuality.Trace
variable {A} (C : Piece A p a)
local notation "U" => C.proj.operator

def component (n : ℕ) : C.lattice →+ C.proj.e.range :=
  AddMonoidHom.mk' (fun x => ⟨digitAt A x.val n,(C.range_iff _).mp x.prop n⟩) (fun _ _ => rfl)

theorem component_step (n : ℕ) (x : C.lattice) : U (C.component (n+1) x) = C.component n x :=
  Subtype.ext (digit_step A x.val n)

private theorem lower {M : Type} [AddCommGroup M] (op : AddMonoid.End M)
    (f : ℕ → M) (step : ∀ i, op (f (i+1)) = f i) (n m : ℕ) :
    (op^m) (f (n+m)) = f n := by
  induction m with
  | zero => rw [pow_zero];rfl
  | succ m ih => rw [← Nat.add_assoc,pow_succ,end_mul,step,ih]

theorem component_pow (n m : ℕ) (x : C.lattice) :
    (U^m) (C.component (n+m) x) = C.component n x :=
  lower (M := ↥C.proj.e.range) U (fun i => C.component i x)
    (fun i => C.component_step i x) n m

def toLevel (n : ℕ) : C.lattice →+ level U n :=
  (C.component n).codRestrict _ fun x => by
    rw [level.mem]
    have e := C.component_pow 0 n x
    rw [Nat.zero_add] at e
    exact e.trans (Subtype.ext (Subtype.ext x.val.prop.1))

theorem toLevel_surj [NumberField k] (n : ℕ) : Function.Surjective (C.toLevel n) := by
  intro x
  have hh := extendLevel (M := ↥C.proj.e.range) U C.surjective n x
  obtain ⟨y,h0,hn,hstep⟩ := hh
  let t : Y := ⟨fun i => (y i).val.val,by
    refine ⟨by exact congrArg (fun z : C.proj.e.range => z.val.val) h0,fun i => ?_⟩
    rw [pi_smul]
    exact congrArg (fun z : C.proj.e.range => z.val.val) (hstep i)⟩
  have ht : t ∈ C.lattice := (C.range_iff _).mpr fun i => (y i).prop
  exact ⟨⟨t,ht⟩,Subtype.ext hn⟩

theorem toLevel_zero (n : ℕ) (x : C.lattice) :
    C.toLevel n x = 0 ↔ x ∈ multiples ϖ n C.lattice := by
  refine Iff.trans ?_ ((value_zero x.val n).trans (C.multiples_iff x n))
  exact ⟨fun e => congrArg (fun z : level U n => z.val.val.val) e,
    fun e => Subtype.ext (Subtype.ext (Subtype.ext e))⟩

private def quotient {B W : Type} [AddCommGroup B] [AddCommGroup W] [Module (Coeff.O p a) B]
    (n : ℕ) (f : B →+ W) (h : ∀ x, f x = 0 ↔ x ∈ multiples ϖ n B) :
    Dig ϖ n B →+ W :=
  QuotientAddGroup.lift (multiples ϖ n B).toAddSubgroup f (fun x hx => (h x).mpr hx)

def digitAdd (n : ℕ) : Dig ϖ n C.lattice →+ level U n :=
  quotient (p := p) (a := a) (B := ↥C.lattice) (W := ↥(level U n)) n (C.toLevel n) (C.toLevel_zero n)

theorem digitAdd_mk (n : ℕ) (x : C.lattice) :
    C.digitAdd n (Submodule.Quotient.mk x) = C.toLevel n x := rfl

private def quotientEquiv {B W : Type} [AddCommGroup B] [AddCommGroup W] [Module (Coeff.O p a) B]
    (n : ℕ) (f : B →+ W) (h : ∀ x, f x = 0 ↔ x ∈ multiples ϖ n B) (sur : Function.Surjective f) :
    Dig ϖ n B ≃+ W :=
  AddEquiv.ofBijective (quotient n f h) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((h x).mp hx)
    · intro x
      obtain ⟨y,rfl⟩ := sur x
      exact ⟨Submodule.Quotient.mk y,rfl⟩)

def digitEquiv [NumberField k] (n : ℕ) : Dig ϖ n C.lattice ≃+ level U n :=
  quotientEquiv (p := p) (a := a) (B := ↥C.lattice) (W := ↥(level U n)) n
    (C.toLevel n) (C.toLevel_zero n) (C.toLevel_surj n)

theorem digitEquiv_mk [NumberField k] (n : ℕ) (x : C.lattice) :
    C.digitEquiv n (Submodule.Quotient.mk x) = C.toLevel n x := rfl

theorem reduce (n m : ℕ) (x : C.lattice) :
    level.reduce U n m (C.toLevel (n+m) x) = C.toLevel n x :=
  Subtype.ext (C.component_pow n m x)
end Piece
end QADuality
#print axioms QADuality.extendLevel
#print axioms QADuality.Piece.toLevel_surj
#print axioms QADuality.Piece.digitEquiv
#print axioms QADuality.Piece.reduce
