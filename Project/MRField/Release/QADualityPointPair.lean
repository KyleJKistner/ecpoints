import MRField.Release.QADualitySupport
import MRField.Release.QADualityGrid

/-!
# Selection of the same projected constituent on the two twists

A finite family summing to one is fixed before seeing the character.
The selection uses the original full tower on the direct side. The
inverse side is allowed to have its own division tower. The resulting
cochains are chosen once per character and normalized independently.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 470000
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
open AlgebraicGeometry OAI.NumberTheory.Transcendence MRScout.Abelian
variable {A} [Algebra k ℂ] {L : (group A).alg.X.Line}
    {T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L}
    {j : AlgebraicClosure k →ₐ[k] ℂ}
local notation "Q" => Fraction.RatRing p (AddMonoid.End (Tors A p a k))

omit [Algebra k ℂ] in
theorem Piece.supported_of_visible (C : Piece A p a)
    (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ) (Z : PointTower A p a φ hc)
    (n : ℕ) (h : VisibleAt φ hc Z C.proj.e n) :
    C.Supported φ hc (C.fromTower φ hc Z) := by
  refine ⟨n,?_⟩
  rintro ⟨y,hy⟩
  exact h ⟨y.val,funext fun g => Subtype.ext (hy g).symm⟩

variable {I : Type} [Fintype I] {x : I → Fraction.RatRing p (AddMonoid.End (Tors A p a k))}
    (P : ∀ i, Projection A T j (x i)) (hT : T.Positive)
    (hx : ∀ i, x i ∈ generated A p a k) (one : ∑ i, x i = 1)

include hT hx one in
theorem select_pair [NumberField k] (χ : Character k)
    (o : orderOf χ = p^(a+1))
    (Z : PointTower A p a (Character.rotation o) (Character.locally_constant o))
    (hz : Z.Full) :
    ∃ i, (P i).direct.Supported (Character.rotation o) (Character.locally_constant o)
          ((P i).direct.fromTower (Character.rotation o) (Character.locally_constant o) Z) ∧
      ∃ W : PointTower A p a (Character.rotation o)⁻¹ (inv_lc (Character.locally_constant o)),
        (P i).opposite.Supported (Character.rotation o)⁻¹ (inv_lc (Character.locally_constant o))
          ((P i).opposite.fromTower (Character.rotation o)⁻¹ (inv_lc (Character.locally_constant o)) W) := by
  let φ := Character.rotation o
  have hc := Character.locally_constant o
  have ho := Character.onto o
  have hk : χ.ker ≤ φ.ker := (Character.rotation_ker o).symm.le
  have ho' : Function.Surjective (φ⁻¹ : GK k →* Indices p a) := by
    intro t
    obtain ⟨g,hg⟩ := ho t⁻¹
    exact ⟨g,(congrArg Inv.inv hg).trans (inv_inv t)⟩
  have hk' : χ.ker ≤ (φ⁻¹).ker := by
    intro g hg
    rw [MonoidHom.mem_ker,MonoidHom.inv_apply,MonoidHom.mem_ker.mp (hk hg),inv_one]
  have : Module.Finite ℤ (Change.model A φ hc).fixed := mw (LastStep p a) A φ hc ho hk
  have : Module.Finite ℤ (Change.model A φ⁻¹ (inv_lc hc)).fixed :=
    mw (LastStep p a) A φ⁻¹ (inv_lc hc) ho' hk'
  obtain ⟨N,i,h⟩ := QADuality.select P φ hc Z one hz
  obtain ⟨W,n,hw⟩ := (P i).support φ hc hT (hx i) Z (N+1) h
  exact ⟨i,(P i).direct.supported_of_visible φ hc Z _ h,W,
    (P i).opposite.supported_of_visible φ⁻¹ (inv_lc hc) W _ hw⟩

include hT hx one in
theorem pointpair [NumberField k] {m : ℕ} {χ : Character k}
    (h : atLayer A p a (m+1) χ) :
    ∃ i, (P i).direct.Active m false χ ∧ (P i).opposite.Active m true χ := by
  obtain ⟨o,⟨Z,hZ⟩,_⟩ := h
  obtain ⟨i,h₁,W,h₂⟩ := select_pair P hT hx one _ o Z hZ
  exact ⟨i,⟨o,Z,h₁⟩,⟨o,W,h₂⟩⟩

include hT hx one in
theorem pointpair_primitive [NumberField k] {m : ℕ} {χ : Character k}
    (h : atLayer A p a (m+1) χ) :
    ∃ i, (P i).direct.Valid m false χ ((P i).direct.value m false χ) ∧
      (P i).opposite.Valid m true χ ((P i).opposite.value m true χ) := by
  obtain ⟨i,h₁,h₂⟩ := pointpair P hT hx one h
  exact ⟨i,(P i).direct.valid false χ h₁,(P i).opposite.valid true χ h₂⟩

end QADuality
#print axioms QADuality.Piece.supported_of_visible
#print axioms QADuality.select_pair
#print axioms QADuality.pointpair
#print axioms QADuality.pointpair_primitive
