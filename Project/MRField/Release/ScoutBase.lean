import MRField.Release.ScoutEmbed

/-!
# Change of field for the corrected product pairing

Compatibility of complex realizations is only needed for the proof.
In particular the two auxiliary twisting characters can be unrelated.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6800
namespace MRScout.Base
open MRField Orbit MRScout.Normal MRScout.Abelian
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open scoped Classical
variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] [Algebra E ℂ] [IsScalarTower k E ℂ]
    (A : SAV.AbVar k) {L : (group A).alg.X.Line}
    (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
    (j : AlgebraicClosure K →ₐ[K] ℂ) (u : AlgebraicClosure E →ₐ[E] ℂ)
    (f : SAV.Lift k K E)
local notation "P" => A.Point (AlgebraicClosure K)
local notation "Q" => A.Point (AlgebraicClosure E)
local notation "U" => (AlgebraicClosure K)ˣ

def push := Units.map f.top.toRingHom.toMonoidHom

theorem point (h : ∀ z, u (f.top z) = j z) (x : P) :
    ThetaField.point u A (A.map f.top x) = ThetaField.point j A x := by
  have e : (u.restrictScalars k).comp f.top = j.restrictScalars k := AlgHom.ext h
  change (compare A ℂ).symm (A.map (u.restrictScalars k) (A.map f.top x)) = _
  rw [← A.map_comp,e]
  rfl

theorem ordinary (h : ∀ z, u (f.top z) = j z) {n : ℕ} (x y : P)
    (hx : n • x = 0) (hy : n • y = 0) :
    push f (Local.weil A T j n x y) = Local.weil A T u n (A.map f.top x) (A.map f.top y) := by
  have e (t : U) : ThetaField.push u (push f t) = ThetaField.push j t := Units.ext (h t.val)
  have fx : n • A.map f.top x = 0 := by rw [← map_nsmul,hx,map_zero]
  have fy : n • A.map f.top y = 0 := by rw [← map_nsmul,hy,map_zero]
  apply ThetaField.faithful u
  rw [e,Local.weil,Local.weil,Central.comm,Central.comm,map_div,map_div,
    ThetaField.realize j A T _ _ hy,ThetaField.realize j A T _ _ hx,
    ThetaField.realize u A T _ _ fy,ThetaField.realize u A T _ _ fx,
    point A j u f h,point A j u f h]

variable {p a : ℕ} [hp : Fact p.Prime] (φ : SAV.GK K →* Indices p a)
  (ψ : SAV.GK E →* Indices p a) (hc : IsLocallyConstant φ) (hd : IsLocallyConstant ψ) (r : ℕ)
local notation "V" => Points p a P
local notation "W" => Points p a Q
local notation "D" => delta p a P
local notation "F" => delta p a Q
local notation "N" => p^(r+1)
local notation "ι" => Change.embed A p a f

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] [Algebra E ℂ] [IsScalarTower k E ℂ] in
theorem power (x : V) : ι ((D ^ r) x) = (F ^ r) (ι x) :=
  LiftGap.powers (Change.delta_map A p a f) r x

omit [Algebra K ℂ] [IsScalarTower k K ℂ] [Algebra E ℂ] [IsScalarTower k E ℂ] in
theorem first (x : V) :
    (Correct.data A ψ hd r).one.H (ι x) = ι ((Correct.data A φ hc r).one.H x) := by
  obtain ⟨z,rfl⟩ := level.surj D r (Steps.onto A) x
  rw [power]
  have eq : (Correct.data A ψ hd r).one.H ((F ^ r) (ι z)) = N • ι z :=
    DFunLike.congr_fun (Correct.data A ψ hd r).one.right _
  have eq' : (Correct.data A φ hc r).one.H ((D ^ r) z) = N • z :=
    DFunLike.congr_fun (Correct.data A φ hc r).one.right _
  rw [eq,eq',map_nsmul]

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] [Algebra E ℂ] [IsScalarTower k E ℂ] in
theorem second (x : V) : block p a Q (ι x) = ι (block p a P x) := by
  apply Subtype.ext
  funext i
  exact (map_sub (A.map f.top) (x.val i) (x.val ((rot p a)⁻¹ * i))).symm

theorem value (h : ∀ z, u (f.top z) = j z) (x y : V)
    (hx : (D ^ r) x = 0) (hy : (D ^ r) y = 0) :
    push f (Correct.value A T j φ hc r x y).toMul =
      (Correct.value A T u ψ hd r (ι x) (ι y)).toMul := by
  let l := Correct.data A φ hc r
  obtain ⟨v,hv⟩ := l.one.onto x
  obtain ⟨w,hw⟩ := l.two y
  have kv : N • v = 0 := first_kill l.one _ (by rw [hv,hx])
  have kw : N • w = 0 := second_kill _ (by rw [hw];exact l.kill y hy)
  have kx : (F^r) (ι x) = 0 := by rw [← power,hx,map_zero]
  have ky : (F^r) (ι y) = 0 := by rw [← power,hy,map_zero]
  have ev : (Correct.data A ψ hd r).one.H (ι v) = ι x :=
    (first A f φ ψ hc hd r v).trans (congrArg ι hv)
  have ew : block p a Q (ι w) = ι y := (second A f w).trans (congrArg ι hw)
  rw [Correct.evaluate A T j φ hc r x y hx hy v w hv hw,map_prod,
    Correct.evaluate A T u ψ hd r _ _ kx ky _ _ ev ew]
  exact Finset.prod_congr rfl fun i _ =>
    ordinary A T j u f h _ _ (coord kv i) (coord kw i)

end MRScout.Base
#print axioms MRScout.Base.value
