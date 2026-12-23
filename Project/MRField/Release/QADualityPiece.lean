import MRField.Release.QADualityTate
import MRField.Release.QADualityProjection

/-!
# The saturated lattice of a selected constituent

Take the kernel of u − π^l on the full trace limit. It is the
inverse limit of the image of the torsion projector. Its reduction
embeds in the full trace reduction at every precision.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 270000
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

structure Piece (p a : ℕ) [Fact p.Prime] where
  l : ℕ
  proj : Projector (param A p a k) l
  effective : Effective A proj.e

namespace Projection
open AlgebraicGeometry OAI.NumberTheory.Transcendence MRScout.Abelian
variable {A} [Algebra k ℂ] {L : (group A).alg.X.Line}
    {T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L}
    {j : AlgebraicClosure k →ₐ[k] ℂ}
    {x : Fraction.RatRing p (AddMonoid.End (Tors A p a k))}
    (P : Projection A T j x)

def direct : Piece A p a := ⟨P.l,P.first,P.arithmetic.left⟩

def opposite : Piece A p a := ⟨P.l,P.second,P.arithmetic.right⟩
end Projection

namespace Piece
open QADuality.Trace
variable {A} (C : Piece A p a)

def lattice : Submodule R Y where
  carrier := {x | C.effective.tate x = ϖ^C.l • x}
  zero_mem' := by simp only [Set.mem_setOf_eq,map_zero,smul_zero]
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [map_add,hx,hy,smul_add]
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [map_smul,hx,smul_comm]

theorem mem (x : Y) : x ∈ C.lattice ↔ C.effective.tate x = ϖ^C.l • x := Iff.rfl

/-- The integral scaled projection into the saturated lattice. -/
def project : Y →ₗ[R] C.lattice :=
  C.effective.tate.codRestrict C.lattice (C.effective.tate_square C.proj.square)

theorem project_val (x : Y) (n : ℕ) :
    digitAt A (C.project x).val n = C.proj.e (digitAt A x n) := rfl

theorem project_on (x : C.lattice) : C.project x.val = ϖ^C.l • x := Subtype.ext x.prop

theorem range_iff (x : Y) :
    x ∈ C.lattice ↔ ∀ n, digitAt A x n ∈ C.proj.e.range := by
  constructor
  · intro hx n
    refine ⟨digitAt A x (n+C.l),?_⟩
    refine (C.effective.tate_digit x (n+C.l)).symm.trans ?_
    rw [(C.mem _).mp hx,digit_pow]
    suffices ∀ m, (E^m) (digitAt A x (n+m)) = digitAt A x n from this C.l
    intro m
    induction m with
    | zero => rw [pow_zero];rfl
    | succ m ih => rw [pow_succ E,← Nat.add_assoc,end_mul,digit_step,ih]
  · intro hx
    rw [mem]
    apply Subtype.ext
    funext n
    obtain ⟨v,hv⟩ := hx n
    suffices digitAt A (C.effective.tate x) n = digitAt A (ϖ^C.l • x) n from
      congrArg Subtype.val this
    rw [C.effective.tate_digit,digit_pow,← hv]
    exact C.proj.square v

theorem saturated {x : Y} (n : ℕ) (h : ϖ^n • x ∈ C.lattice) : x ∈ C.lattice := by
  rw [mem,map_smul,smul_comm (ϖ^C.l)] at h
  exact regular_tate p a (Geom A) n h

theorem regular : MRChecks.Power.regular ϖ C.lattice := by
  intro n x y e
  exact Subtype.ext (regular_tate p a (Geom A) n (congrArg Subtype.val e))

theorem multiples_iff (x : C.lattice) (n : ℕ) :
    x.val ∈ multiples ϖ n Y ↔ x ∈ multiples ϖ n C.lattice := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨⟨y,C.saturated n (hy ▸ x.prop)⟩,Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩

def digitMap (n : ℕ) : Dig ϖ n C.lattice →ₗ[R] Dig ϖ n Y :=
  Submodule.mapQ _ _ C.lattice.subtype (fun x hx => (C.multiples_iff x n).mpr hx)

theorem digit_injective (n : ℕ) : Function.Injective (C.digitMap n) := by
  intro x y h
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change (Submodule.Quotient.mk x.val : Dig ϖ n Y) = Submodule.Quotient.mk y.val at h
  rw [Submodule.Quotient.eq] at h ⊢
  exact (C.multiples_iff (x-y) n).mp h

theorem finite [NumberField k] (n : ℕ) : Finite (Dig ϖ n C.lattice) := by
  have := QAInterp.finite_one A p a
  have := QAInterp.finite_digits ϖ (T := Y) n
  exact Finite.of_injective _ (C.digit_injective n)

theorem invariant (g : G) (x : Y) (hx : x ∈ C.lattice) : ρ g x ∈ C.lattice := by
  rw [mem,C.effective.tate_galois,(C.mem x).mp hx,map_smul]

def representation : G →* Module.End R C.lattice where
  toFun g := (ρ g).restrict (C.invariant g)
  map_one' := by
    ext x : 1
    apply Subtype.ext
    change ρ 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x : 1
    apply Subtype.ext
    change ρ (g*h) x.val = ρ g (ρ h x.val)
    rw [map_mul]
    rfl

theorem equivariant (g : G) (x : Y) : C.project (ρ g x) = C.representation g (C.project x) :=
  Subtype.ext (C.effective.tate_galois g x)

def coeCochain : (G → C.lattice) →ₗ[R] (G → Y) where
  toFun z := fun g => (z g).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {W : Type} (places : W → Set (GK k)) (ψ : W → GK k → Indices p a)
def localTests : Submodule R (G → C.lattice) := (conditions A places ψ).comap C.coeCochain

theorem project_local {z : G → Y} (h : z ∈ conditions A places ψ) :
    (fun g => C.project (z g)) ∈ C.localTests places ψ := C.effective.tate_conditions h

end Piece
end QADuality
#print axioms QADuality.Projection.direct
#print axioms QADuality.Projection.opposite
#print axioms QADuality.Piece.range_iff
#print axioms QADuality.Piece.saturated
#print axioms QADuality.Piece.finite
#print axioms QADuality.Piece.equivariant
#print axioms QADuality.Piece.project_local
