import MRField.Release.ScoutCentral
import MRField.Release.ScoutWeil

/-!
# A factor set from the analytic theta frame

For x arbitrary and y killed by n, evaluate the nth power of the
normalized difference. The second argument must have order dividing n
for this expression to be intrinsic and Galois equivariant.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3200
namespace MRScout.Theta
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.NumberTheory.Transcendence.Analytic
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize

variable {k : Type} [Field k] {s : (Sp k).pt ℂ} {A : AGp (Sp k)}
    {L : A.alg.X.Line} (h : A.AbVar) (T : A.Theta s L) {n : ℕ}

theorem difference (z u v : A.Lie s) :
    T.diff z u * T.diff (z+u) v = T.diff z (u+v) * T.diff u v := by
  simp only [AGp.Theta.diff,add_assoc,map_add,LinearMap.add_apply,expU_add]
  apply Units.ext
  simp only [Units.val_mul,Units.val_div_eq_div_val]
  field_simp

def logarithm (h : A.AbVar) (x : A.pt s) : A.Lie s :=
  (h.toGood.exp_surjective s x).choose

theorem exp_log (h : A.AbVar) (x : A.pt s) : A.exp s (logarithm h x) = x :=
  (h.toGood.exp_surjective s x).choose_spec

theorem integral (h : A.AbVar) {x : A.pt s} (hx : n • x = 0) :
    n • logarithm h x ∈ A.lattice s :=
  mem_lattice.mpr (by rw [map_nsmul,exp_log,hx])

def value (h : A.AbVar) (T : A.Theta s L) (n : ℕ) (x y : A.pt s) : ℂˣ :=
  T.diff (logarithm h x) (logarithm h y) ^ n

theorem read (z w : A.Lie s) (hw : n • w ∈ A.lattice s) :
    value h T n (A.exp s z) (A.exp s w) = T.diff z w ^ n := by
  have e : logarithm h (A.exp s w) - w ∈ A.lattice s :=
    mem_lattice.mpr (by rw [map_sub,exp_log,sub_self])
  have eq (u) : T.diff u (logarithm h (A.exp s w)) = T.diff u w := by
    simpa using T.diff_periodic u w e
  obtain ⟨a,_,_,ha⟩ := T.descend_diff h n hw
  rw [value,eq,← ha,← ha,exp_log]

theorem factor (n : ℕ) : Central.Factor n (value h T n) := by
  intro a x y hx hy
  obtain ⟨z,rfl⟩ := h.toGood.exp_surjective s a
  obtain ⟨u,rfl⟩ := h.toGood.exp_surjective s x
  obtain ⟨v,rfl⟩ := h.toGood.exp_surjective s y
  have hu : n • u ∈ A.lattice s := mem_lattice.mpr (by rw [map_nsmul,hx])
  have hv : n • v ∈ A.lattice s := mem_lattice.mpr (by rw [map_nsmul,hy])
  have hw : n • (u+v) ∈ A.lattice s :=
    by rw [smul_add]; exact Submodule.add_mem _ hu hv
  rw [← map_add, ← map_add,read h T _ _ hu,read h T _ _ hv,
    read h T _ _ hw,read h T _ _ hv, ← mul_pow,← mul_pow,difference]

theorem conjugate (σ : ℂ ≃+* ℂ) (e : s.map σ.toRingHom = s)
    (x y : A.pt s) (hy : n • y = 0) :
    Units.map σ.toRingHom (value h T n x y) =
      value h T n (A.map _ e x) (A.map _ e y) := by
  exact T.conjugate_diff h n σ e (integral h hy)
    (integral h (show n • A.map _ e y = 0 by rw [← map_nsmul,hy,map_zero]))
    (by rw [exp_log,exp_log]) (by rw [exp_log,exp_log])

theorem killed (x y : A.pt s) (hx : n • x = 0) (hy : n • y = 0) :
    Central.comm (value h T n) x y ^ n = 1 := by
  rw [Central.comm,value,value,← div_pow,T.diff_ratio,← expU_nat_mul,
    ← expU_nat_mul,← T.nsmul_bracket,← T.bracket_nsmul]
  exact expU_eq_one.mpr (T.integral _ _ (integral h hx) (integral h hy))

theorem pairing (p : T.Positive) (hn : 0 < n) (x y : A.lattice s) :
    (Central.comm (value h T n) (divide n x) (divide n y)).val =
      (T.riemann h p).cyclo n x y := by
  have nz : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have nd (v : A.lattice s) : n • ((n : ℂ)⁻¹ • v.val) = v.val := by
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_inv_smul₀ nz]
  have per (v : A.lattice s) : n • ((n : ℂ)⁻¹ • v.val) ∈ A.lattice s :=
    by rw [nd]; exact v.property
  rw [Central.comm,divide,divide,read h T _ _ (per y),read h T _ _ (per x),
    Riemann.cyclo,← div_pow,T.diff_ratio,← expU_nat_mul,val_expU]
  congr 1
  apply mul_left_cancel₀ nz
  rw [← T.nsmul_bracket,← T.bracket_nsmul,nd,nd,AGp.Theta.bracket,T.pair h p,
    ← Riemann.intForm_cast,Complex.ofReal_intCast]
  field_simp

end MRScout.Theta
#print axioms MRScout.Theta.factor
#print axioms MRScout.Theta.conjugate
#print axioms MRScout.Theta.killed
#print axioms MRScout.Theta.pairing
