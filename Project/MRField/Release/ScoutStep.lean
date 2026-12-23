import MRField.Release.ScoutCorrect

/-!
# The corrected product is a compatible system

Its level-r value on πx,y equals the level-(r+1) value on x,y
when π^r kills y. This follows directly from the analytic difference
formula. We can change the auxiliary character at the same time.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4800
namespace MRScout.Steps
open MRField Orbit MRScout.Abelian
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.NumberTheory.Transcendence.Analytic
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize

theorem analytic {k : Type} [Field k] {s : (Sp k).pt ℂ} {A : AGp (Sp k)}
    {L : A.alg.X.Line} (h : A.AbVar) (T : A.Theta s L) {n m : ℕ}
    (x y : A.pt s) (hx : (m*n) • x = 0) (hy : n • y = 0) :
    Central.comm (MRScout.Theta.value h T (m*n)) x y =
    Central.comm (MRScout.Theta.value h T n) (m • x) y := by
  let u := MRScout.Theta.logarithm h x
  let v := MRScout.Theta.logarithm h y
  have hu : n • (m • u) ∈ A.lattice s := by
    rw [← mul_smul,mul_comm]
    exact MRScout.Theta.integral h hx
  have hv : n • v ∈ A.lattice s := MRScout.Theta.integral h hy
  have ex : A.exp s (m • u) = m • x := by rw [map_nsmul,show A.exp s u = x from MRScout.Theta.exp_log h x]
  have ey : A.exp s v = y := MRScout.Theta.exp_log h y
  have e : Central.comm (MRScout.Theta.value h T n) (m • x) y =
      T.diff (m • u) v ^ n / T.diff v (m • u) ^ n := by
    rw [Central.comm, ← ex, ← ey,MRScout.Theta.read h T _ _ hv,MRScout.Theta.read h T _ _ hu]
  rw [e]
  change T.diff u v ^ (m*n) / T.diff v u ^ (m*n) = _
  rw [← div_pow,← div_pow,T.diff_ratio,T.diff_ratio,← expU_nat_mul,← expU_nat_mul,
    T.nsmul_bracket,Nat.cast_mul,mul_comm (m : ℂ),mul_assoc]

variable {M G G' : Type} [AddCommGroup M] [Group G] [TopologicalSpace G]
  [Group G'] [TopologicalSpace G'] {ρ : DiscreteAction G M} {σ : DiscreteAction G' M}
  {D : AddMonoid.End M} {n m p a r : ℕ}

theorem unique (hs : Function.Surjective D)
    (f : Normal.First ρ D n r) (f' : Normal.First σ D n r) : f.H = f'.H := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := level.surj D r hs x
  exact DFunLike.congr_fun (f.right.trans f'.right.symm) y

theorem divide {q : ℕ} (hs : Function.Surjective D)
    (f : Normal.First ρ D n r) (f' : Normal.First σ D q (r+1)) (eq : q = m*n) (x : M) :
    f.H (m • x) = D (f'.H x) := by
  subst q
  obtain ⟨y,rfl⟩ := level.surj D (r+1) hs x
  have hi : f'.H ((D ^ (r+1)) y) = (m*n) • y := DFunLike.congr_fun f'.right y
  have lo : f.H ((D ^ r) (D y)) = n • D y := DFunLike.congr_fun f.right _
  rw [map_nsmul,hi,pow_succ D r,MRField.end_mul,lo,map_nsmul,mul_smul]

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]
  [Algebra K ℂ] [IsScalarTower k K ℂ] (A : SAV.AbVar k)
  {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
  (j : AlgebraicClosure K →ₐ[K] ℂ)
local notation "G₀" => SAV.GK K
local notation "P" => A.Point (AlgebraicClosure K)

theorem ordinary (x y : P) (hx : (m*n) • x = 0) (hy : n • y = 0) :
    Local.weil A T j (m*n) x y = Local.weil A T j n (m • x) y := by
  have h₁ : (m*n) • y = 0 := by rw [mul_smul,hy,smul_zero]
  have h₂ : n • (m • x) = 0 := by rw [← mul_smul,mul_comm,hx]
  apply ThetaField.faithful j
  rw [Local.weil,Local.weil,Central.comm,Central.comm,map_div,map_div,
    ThetaField.realize j A T _ _ h₁,ThetaField.realize j A T _ _ hx,
    ThetaField.realize j A T _ _ hy,ThetaField.realize j A T _ _ h₂,map_nsmul]
  exact analytic (abVar A) T _ _ (by rw [← map_nsmul,hx,map_zero])
    (by rw [← map_nsmul,hy,map_zero])

variable [hp : Fact p.Prime] (φ ψ : SAV.GK K →* Indices p a)
  (hc : IsLocallyConstant φ) (hc' : IsLocallyConstant ψ)
local notation "V" => Points p a P
local notation "π₀" => delta p a P
local notation "B" => Normal.block p a P

omit [Algebra K ℂ] [IsScalarTower k K ℂ] in
theorem onto : Function.Surjective (delta p a (A.Point (AlgebraicClosure K))) := by
  let : CharZero k := (algebraMap k ℂ).charZero
  let φ₀ : G₀ →* Indices p a := 1
  exact (Orbit.ramified p a (pointAction A K) φ₀ ((IsLocallyConstant.iff_eventually_eq _).mpr (fun _ => Filter.Eventually.of_forall fun _ => rfl))).surj
    (Orbit.divide _ _ (SAV.PowAPI.surj A _ hp.out.pos))

theorem same (x y : V) (hx : (π₀ ^ r) x = 0) (hy : (π₀ ^ r) y = 0) :
    Correct.value A T j φ hc r x y = Correct.value A T j ψ hc' r x y := by
  let l := Correct.data A φ hc r
  let l' := Correct.data A ψ hc' r
  have e := unique (onto A) l.one l'.one
  obtain ⟨u,hu⟩ := l.one.onto x
  obtain ⟨v,hv⟩ := l.two y
  apply Additive.toMul.injective
  exact (Correct.evaluate A T j φ hc r _ _ hx hy _ _ hu hv).trans
    (Correct.evaluate A T j ψ hc' r _ _ hx hy u v
      ((DFunLike.congr_fun e u).symm.trans hu) hv).symm

theorem transition (x y : V) (hx : (π₀ ^ (r+1)) x = 0) (hy : (π₀ ^ r) y = 0) :
    Correct.value A T j φ hc (r+1) x y = Correct.value A T j ψ hc' r (π₀ x) y := by
  let l := Correct.data A ψ hc' r
  let l' := Correct.data A φ hc (r+1)
  obtain ⟨u,hu⟩ := l'.one.onto x
  obtain ⟨v,hv⟩ := l.two y
  have ex : (π₀ ^ r) (π₀ x) = 0 := by rw [← MRField.end_mul,← pow_succ,hx]
  have ey : (π₀ ^ (r+1)) y = 0 := by rw [pow_succ' π₀ r,MRField.end_mul,hy,map_zero]
  have step : l.one.H (p • u) = π₀ x := by
    rw [← hu]
    have e : p^(r+1+1) = p * p^(r+1) := pow_succ' _ _
    exact divide (onto A) l.one l'.one e u
  have killu : p^(r+1+1) • u = 0 := Normal.first_kill l'.one _ (by rw [hu,hx])
  have killv : p^(r+1) • v = 0 := Normal.second_kill _ (by rw [hv]; exact l.kill y hy)
  apply Additive.toMul.injective
  rw [Correct.evaluate A T j φ hc (r+1) _ _ hx ey u v hu hv,
    Correct.evaluate A T j ψ hc' r _ _ ex hy (p • u) v step hv]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_succ' p (r+1)]
  exact ordinary A T j _ _ (by rw [← pow_succ' p (r+1)];exact Normal.coord killu i)
    (Normal.coord killv i)

end MRScout.Steps
#print axioms MRScout.Steps.ordinary
#print axioms MRScout.Steps.same
#print axioms MRScout.Steps.transition
