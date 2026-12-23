import MRField.Release.ScoutTest

/-!
# The right radical at every parameter level

The test column for z is independent of y. Thus every ordinary component
functional against z is represented by a corrected pairing.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5400
namespace MRScout.Right
open MRField Orbit MRScout.Normal MRScout.Test MRScout.Abelian
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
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

theorem represent (i : Indices p a) (z : P) (hz : N • z = 0) :
    ∃ x : V, (D ^ r) x = 0 ∧ ∀ y : V, (D ^ r) y = 0 →
      (Correct.value A T j φ hc r x y).toMul = Local.weil A T j N z (y.val i) := by
  let l := Correct.data A φ hc r
  let u := column (turn p a) i z
  have hu : N • u = 0 := column_kill _ _ hz
  have hk : (D ^ r) (l.one.H u) = 0 := (DFunLike.congr_fun l.one.left u).trans hu
  refine ⟨l.one.H u,hk,?_⟩
  intro y hy
  obtain ⟨v,hv⟩ := l.two y
  have he : N • v = 0 := second_kill _ (by rw [hv]; exact l.kill _ hy)
  have hb := Correct.form A T j N
  rw [Correct.value,Normal.evaluate l hb _ _ hk hy u v rfl hv]
  have eq : total (Correct.scalar A T j N) u v =
      Correct.scalar A T j N z ((B v).val i) := test hb (turn p a) i z v hz he
  rw [eq,hv]
  rfl

theorem radical {d : ℕ} (ctrl : Bounds.Control A T d)
    (y : V) (hy : (D ^ r) y = 0)
    (eq : ∀ x : V, (D ^ r) x = 0 → Correct.value A T j φ hc r x y = 0) :
    d • y = 0 := by
  have kill : N • y = 0 := by
    rw [pow_succ' p r,mul_smul,(Correct.data A φ hc r).kill y hy,smul_zero]
  apply Subtype.ext
  funext i
  apply ctrl j (pow_pos hp.out.pos _) (y.val i) (coord kill i)
  intro z hz
  obtain ⟨x,hx,he⟩ := represent A T j φ hc r i z hz
  rw [← he _ hy,eq _ hx]
  rfl

end MRScout.Right
#print axioms MRScout.Right.radical
