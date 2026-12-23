import MRField.Release.QADualityRows
import MRField.Release.QADualityArrays
import MRField.Release.QADualityAdicAction

/-!
# Embedding the actual trace lattice in the extended Tate representation

The additive injection contains all basis vectors. It identifies the
positive translation, geometric matrices and Galois action in one and
the same coordinate system.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6600
namespace QADuality.Comparison
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open Matrix Groups MumfordTate MRScout.Abelian MRScout.Fields MRScout.Digits
open MRField Orbit QAInterp
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential
variable {K : IntermediateField ℚ ℂ} [NumberField K] {A : SAV.AbVar K}
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
variable (p a : ℕ) [hp : Fact p.Prime] (e : (n → ℤ) ≃ₗ[ℤ] MRScout.Digits.L A)
local notation "P" => A.Point (AlgebraicClosure K)
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Points p a (Geom A)
local notation "H" => LastStep p a
local notation "F" => Cyclo.L p a
local notation "O" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ζ" => Cyclo.zeta p a
abbrev prime (p : ℕ) [hp : Fact p.Prime] : Nat.Primes := ⟨p,hp.out⟩
local notation "ℓ" => prime p
local notation "f₀" => Adic.coord (prime p) e
local notation "ρ" => QAInterp.rep (pointAction A K) p a
local notation "B" => CategoryTheory.End (group A)

def embed : Y →+ (n → F) :=
  (Regular.array p a f₀).comp Cofinal.rows.toAddMonoidHom

omit [DecidableEq n] in
theorem injective : Function.Injective (embed p a e) :=
  (Regular.array_injective p a f₀ (Adic.injective ℓ e)).comp Cofinal.rows.injective

omit [Fintype n] in
theorem basis (j : n) : ∃ x, embed p a e x = Pi.single j 1 := by
  let y := Adic.periodTower ℓ (e (Pi.single j 1))
  obtain ⟨x,hx⟩ := (Cofinal.rows (p := p) (a := a) (M := Geom A)).surjective
    (Regular.sample p a y)
  refine ⟨x,?_⟩
  change Regular.array p a f₀ (Cofinal.rows x) = _
  rw [hx]
  exact Regular.array_basis p a f₀ y j (Adic.coord_basis ℓ e j)

theorem span : Submodule.span F (Set.range (embed p a e)) = ⊤ := by
  apply top_unique
  intro v _
  have h : v = ∑ j, v j • (Pi.single j 1 : n → F) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (basis p a e j))

omit [DecidableEq n] [Fintype n] in
theorem translate (x : Y) :
    embed p a e (Coeff.z p a • x) = ζ • embed p a e x := by
  change Regular.array p a f₀ (Cofinal.rows (Coeff.z p a • x)) = _
  rw [Cofinal.shifted,Regular.array_rotate]
  rfl

omit [DecidableEq n] [Fintype n] in
theorem parameter (x : Y) :
    embed p a e (ϖ • x) = (ζ-1) • embed p a e x := by
  rw [Coeff.pi,sub_smul (Coeff.z p a) 1 x,one_smul,map_sub,translate,sub_smul,one_smul]

omit [DecidableEq n] [Fintype n] in
theorem power (x : Y) (b : ℕ) :
    embed p a e (ϖ^b • x) = (ζ-1)^b • embed p a e x := by
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ' ϖ,mul_smul,parameter,ih,← mul_smul,← pow_succ']

omit [DecidableEq n] in
theorem matrix (T : P →+ P) (D : Matrix n n ℚ_[p])
    (h : ∀ x, f₀ (PTate.map T x) = D *ᵥ f₀ x) (x y : Y)
    (he : ∀ b, y.val b = Orbit.map H T (x.val b)) :
    embed p a e y = D.map (algebraMap ℚ_[p] F) *ᵥ embed p a e x := by
  change Regular.array p a f₀ (Cofinal.rows y) = _
  rw [Cofinal.natural x y T he]
  exact Regular.array_matrix p a f₀ (PTate.map T) D h (Cofinal.rows x)

theorem galois (h : Reads (prime p) X e) (g : GK K) (x : Y) :
    embed p a e (ρ (absolute K g) x) =
      (X.rhoAdic ℓ g).val.map (algebraMap ℚ_[p] F) *ᵥ embed p a e x :=
  matrix p a e (A.act (absolute K g)) _ (Adic.galois ℓ e h g) x _ (fun _ => rfl)

end QADuality.Comparison
#print axioms QADuality.Comparison.injective
#print axioms QADuality.Comparison.span
#print axioms QADuality.Comparison.power
#print axioms QADuality.Comparison.galois
