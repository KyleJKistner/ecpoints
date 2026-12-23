import MRField.Release.ScoutAction
import MRField.Release.ScoutBalanced

/-!
# The full finite dual of the trace twist

Use the same global theta frame and the same integer in all fields.
At level r the quotient is dual to the original level, even at a prime
dividing that integer. The duality is scalar, with values in roots of unity.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6600
namespace MRScout.Full
open MRField Orbit MRScout.Normal MRScout.Abelian MRScout.Tower MRScout.Reduction
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.NumberTheory.Transcendence.Arith.CentralLift
open scoped Classical
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]
  [Algebra K ℂ] [IsScalarTower k K ℂ] (A : SAV.AbVar k)
  {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
  (j : AlgebraicClosure K →ₐ[K] ℂ) {p a : ℕ} [hp : Fact p.Prime]
  (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ) (r : ℕ)
local notation "G" => SAV.GK K
local notation "U" => (AlgebraicClosure K)ˣ
local notation "P" => A.Point (AlgebraicClosure K)
local notation "V" => Points p a P
local notation "D" => delta p a P
local notation "B" => block p a P
local notation "N" => p^(r+1)
local notation "τ" => twist (LastStep p a) (pointAction A K) φ hc
local notation "σ" => twist (LastStep p a) (pointAction A K) φ⁻¹ (Reflect.locally φ hc)
local notation "L₀" => Balanced.form A T j φ hc

theorem law : Pass.Law L₀ τ σ (fun g z => Additive.ofMul (spin g z.toMul)) where
  left := (Orbit.ramified p a (pointAction A K) φ hc).stable
  right := (Orbit.ramified p a (pointAction A K) φ⁻¹ (Reflect.locally φ hc)).stable
  zero g := congrArg Additive.ofMul (map_one (spin g))
  move n g x y hx hy := by
    change Correct.value A T j φ hc n ((τ).act g x) (Reflect.rev ((σ).act g y)) = _
    rw [Reflect.action (pointAction A K) φ hc]
    exact congrArg Additive.ofMul
      (Covariant.galois A T j φ hc n g x (Reflect.rev y) hx (Reflect.killed _ hy)).symm

omit [Algebra K ℂ] [IsScalarTower k K ℂ] in
theorem finite_level : Finite (level D r) := by
  let : CharZero k := (algebraMap k ℂ).charZero
  let τ₀ := (Orbit.ramified p a (pointAction A K) (1 : G →* Indices p a)
    (IsLocallyConstant.const (1 : Indices p a)))
  let S := {x : P | p^r • x = 0}
  have : Finite S := (SAV.PowAPI.finite A (AlgebraicClosure K) (pow_pos hp.out.pos r)).to_subtype
  let u : level D r → Indices p a → S := fun x i =>
    ⟨x.val.val i,Normal.coord (τ₀.killed (show (D^r) x.val = 0 from x.property)) i⟩
  refine Finite.of_injective u (fun x y h => Subtype.ext (Subtype.ext (funext fun i => ?_)))
  exact congrArg Subtype.val (congrFun h i)

variable {c : ℕ}
local notation "F" => parameter L₀ c
local notation "W" => Target L₀ c

theorem bijective (bd : Tower.Bounded (Balanced.form A T j φ hc) c) : Function.Bijective (Descend.dual (Reduction.quotient L₀ c bd) r) := by
  let : CharZero K := (algebraMap K ℂ).charZero
  exact Perfect.bijective (Reduction.quotient L₀ c bd) r (finite_level A c) (finite_level A r)

def duality (bd : Bounded L₀ c) : level F r ≃+ (level D r →+ Additive U) :=
  AddEquiv.ofBijective (Descend.dual (quotient L₀ c bd) r) (bijective A T j φ hc r bd)

theorem equivariant (bd : Tower.Bounded (Balanced.form A T j φ hc) c) (x : V) (y : W) (g : G) (hx : (D^r) x = 0) (hy : (F^r) y = 0) :
    (Descend.value (Reduction.quotient L₀ c bd) r ((τ).act g x) ((Pass.act c (law A T j φ hc)).act g y)).toMul =
      spin g (Descend.value (Reduction.quotient L₀ c bd) r x y).toMul :=
  congrArg Additive.toMul (Pass.equivariant (law A T j φ hc) bd g x y hx hy)

theorem exponent (bd : Tower.Bounded (Balanced.form A T j φ hc) c) (x : V) (y : W) (hx : (D^r) x = 0) (hy : (F^r) y = 0)
    {m : ℕ} (hm : r ≤ Coeff.e p a * m) : (Descend.value (Reduction.quotient L₀ c bd) r x y).toMul ^ (p^m) = 1 := by
  have kill : p^m • x = 0 :=
    (Loss.exact_power (Orbit.ramified p a (pointAction A K) φ hc) m x).mp (up hm hx)
  have eq : p^m • (⟨x,hx⟩ : level D r) = 0 := Subtype.ext kill
  let f := Descend.dual (Reduction.quotient L₀ c bd) r (⟨y,hy⟩ : level F r)
  have he : p^m • f (⟨x,hx⟩ : level D r) = 0 := by rw [← map_nsmul,eq,map_zero]
  exact congrArg Additive.toMul he

end MRScout.Full
#print axioms MRScout.Full.law
#print axioms MRScout.Full.duality
#print axioms MRScout.Full.exponent
