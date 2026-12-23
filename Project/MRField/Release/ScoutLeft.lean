import MRField.Release.ScoutAdjoint

/-!
# The left radical without a perfect integral polarization

At the auxiliary order N², move both translated differences to the second
slot. Testing a single coordinate there and reducing to order N gives the
ordinary Weil functional of an arbitrary input at level r.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6100
namespace MRScout.Left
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
local notation "C" => Adjoint.other p a P
local notation "E" => Adjoint.star p a P

theorem skew (n : ℕ) (x y : P) :
    Local.weil A T j n x y = (Local.weil A T j n y x)⁻¹ := by
  rw [Local.weil,Local.weil,Central.comm,Central.comm,inv_div]

theorem reduce {n : ℕ} (x y : P) (hx : n • x = 0) (hy : (n*n) • y = 0) :
    Correct.scalar A T j n x (n • y) = Correct.scalar A T j (n*n) x y := by
  apply Additive.toMul.injective
  change Local.weil A T j n x (n • y) = Local.weil A T j (n*n) x y
  rw [skew A T j n,skew A T j (n*n),Steps.ordinary A T j y x hy hx]

theorem represent (i : Indices p a) (z : P) (hz : N • z = 0) :
    ∃ y : V, (D ^ r) y = 0 ∧ ∀ x : V, (D ^ r) x = 0 →
      (Correct.value A T j φ hc r x y).toMul = Local.weil A T j N (x.val i) z := by
  let l := Correct.data A φ hc r
  let q := column (turn p a)⁻¹ i z
  have hq : N • q = 0 := column_kill _ _ hz
  have sur : Function.Surjective E :=
    Adjoint.onto (generator (p^(a+1))) (Steps.onto A)
  obtain ⟨v,hv⟩ := l.two q
  obtain ⟨u,hu⟩ := MRField.level.surj E r sur v
  let y := B (N • u)
  have eq : B ((E ^ r) u) = q := by rw [hu,hv]
  have he : (E ^ r) y = 0 := by
    have cs : Commute B (E ^ r) := (Adjoint.commute p a).pow_right r
    rw [show y = B (N • u) by rfl,← MRField.end_mul,cs.symm.eq,MRField.end_mul,
      map_nsmul,map_nsmul,eq,hq]
  have hy : (D ^ r) y = 0 := Adjoint.kernel (generator (p^(a+1))) r y he
  have ku : (N*N) • u = 0 := by
    rw [mul_smul]
    exact second_kill _ (l.kill y hy)
  refine ⟨y,hy,?_⟩
  intro x hx
  obtain ⟨v',hv'⟩ := l.div x
  obtain ⟨w,hw⟩ := Adjoint.other_onto p a l.two v'
  have e : N • C w = x := by rw [hw];exact hv'
  have kw : (N*N) • w = 0 := by
    rw [mul_smul]
    apply Adjoint.bound
    rw [map_nsmul,e]
    exact l.kill x hx
  let X := (D ^ r) (C w)
  have lift : l.one.H X = x := (DFunLike.congr_fun l.one.right (C w)).trans e
  have kX : N • X = 0 := first_kill l.one X (by rw [lift,hx])
  have hb := Correct.form A T j N
  let b := Correct.scalar A T j (N*N)
  have hb' : Form (N*N) b := Correct.form A T j _
  have cmp : total (Correct.scalar A T j N) X (N • u) = total b X u :=
    Finset.sum_congr rfl fun t _ => reduce A T j _ _ (coord kX t) (coord ku t)
  have adj : total b X u = total b (C w) ((E ^ r) u) :=
    Adjoint.diff_pow hb' (generator (p^(a+1))) r (C w) u (moved_zero kw C) ku
  have tq : total b w q = b ((C w).val i) z := by
    have hz' : (N*N) • z = 0 := by rw [mul_smul,hz,smul_zero]
    have h := test (opposite hb') (turn p a)⁻¹ i z w hz' kw
    change total b w q = b (w.val i - w.val ((rot p a)⁻¹⁻¹ * i)) z at h
    rw [inv_inv] at h
    exact h
  rw [Correct.value,Normal.evaluate l hb _ _ hx hy X (N • u) lift rfl,cmp,adj,
    Adjoint.other_move p a hb' w _ kw (moved_zero ku (E ^ r)),eq,tq]
  change Local.weil A T j (N*N) ((C w).val i) z = _
  rw [Steps.ordinary A T j _ _ (coord (moved_zero kw C) i) hz,← e]
  rfl

theorem radical {d : ℕ} (ctrl : Bounds.Control A T d)
    (x : V) (hx : (D ^ r) x = 0)
    (eq : ∀ y : V, (D ^ r) y = 0 → Correct.value A T j φ hc r x y = 0) :
    d • x = 0 := by
  have kill : N • x = 0 := by
    rw [pow_succ' p r,mul_smul,(Correct.data A φ hc r).kill x hx,smul_zero]
  apply Subtype.ext
  funext i
  apply ctrl j (pow_pos hp.out.pos _) (x.val i) (coord kill i)
  intro z hz
  obtain ⟨y,hy,he⟩ := represent A T j φ hc r i z hz
  rw [skew,← he _ hx,eq _ hy]
  exact inv_one

end MRScout.Left
#print axioms MRScout.Left.represent
#print axioms MRScout.Left.radical
