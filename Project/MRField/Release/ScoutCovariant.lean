import MRField.Release.ScoutLoss

/-!
# Galois covariance of the corrected form

The corrected form uses a fixed positive frame over the ground field.
Changing the twisting character leaves the form on the common level
unchanged. Translation of the coordinates reindexes the product.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 5600
namespace MRScout.Covariant
open MRField Orbit MRScout.Normal MRScout.Abelian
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

omit hp in
theorem ordinary (g : G) (x y : P) (hx : N • x = 0) (hy : N • y = 0) :
    spin g (Local.weil A T j N x y) = Local.weil A T j N (A.act g x) (A.act g y) := by
  rw [Local.weil,Local.weil,Central.comm,Central.comm,map_div,
      ThetaField.equivariant j A T g x y hy,ThetaField.equivariant j A T g y x hx]

theorem galois (g : G) (x y : V) (hx : (D ^ r) x = 0) (hy : (D ^ r) y = 0) :
    spin g (Correct.value A T j φ hc r x y).toMul =
      (Correct.value A T j φ hc r ((τ).act g x) ((τ).act g y)).toMul := by
  let l := Correct.data A φ hc r
  obtain ⟨u,hu⟩ := l.one.onto x
  obtain ⟨v,hv⟩ := l.two y
  have h₁ : N • u = 0 := first_kill l.one _ (by rw [hu,hx])
  have h₂ : N • v = 0 := second_kill _ (by rw [hv]; exact l.kill _ hy)
  have st := (Orbit.ramified p a (pointAction A K) φ hc).stable.pow r
  have et {F : AddMonoid.End V} (hs : (τ).stable F) (w : V) :
      F ((τ).act g w) = (τ).act g (F w) := DFunLike.congr_fun (hs g).symm.eq w
  have e₁ : (D ^ r) ((τ).act g x) = 0 := by rw [et st,hx,map_zero]
  have e₂ : (D ^ r) ((τ).act g y) = 0 := by rw [et st,hy,map_zero]
  have ex : l.one.H ((τ).act g u) = (τ).act g x := by rw [et l.one.stable,hu]
  have ey : B ((τ).act g v) = (τ).act g y := by
    rw [et (block_stable p a (pointAction A K) φ hc),hv]
  rw [Correct.evaluate A T j φ hc r x y hx hy u v hu hv,
    Correct.evaluate A T j φ hc r _ _ e₁ e₂ _ _ ex ey,map_prod]
  let σ := Equiv.mulLeft (φ g)⁻¹
  refine Eq.trans ((Equiv.prod_comp σ
    (fun i => spin g (Local.weil A T j N (u.val i) (v.val i)))).symm) ?_
  exact Finset.prod_congr rfl fun i _ =>
    ordinary A T j r g _ _ (coord h₁ (σ i)) (coord h₂ (σ i))

end MRScout.Covariant
#print axioms MRScout.Covariant.galois
