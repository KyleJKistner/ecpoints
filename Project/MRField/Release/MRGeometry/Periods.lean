import OAI.NumberTheory.Transcendence.MixedTate.AV.XPeriods
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-! # Read invariant differentials in any marked H¹ frame

The coordinate and spanning calculation adapts OpenAI's
MixedTate/AV/XMatchCore and XMatchProof (Apache-2.0) to a general field
embedded in the complex numbers. The argument stops at the quotient
Lie algebra. No universal vector extension is required.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 6800
namespace MRGeometry.Periods
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open Groups AGp Geo Cell Module Matrix
variable {k : Type} [Field k] {σ : k →+* ℂ} {G : AGp (Sp k)}
  {n : Type} [DecidableEq n] [Fintype n] [ExpTheory]
local notation "s" => Sp.pt σ
variable (m : G.Mark (Sp.pt σ) n)

def column (x : G.lattice s) (i : n) := (m.rat.symm (G.incQ s x) i : ℂ)

theorem period_column (x : G.lattice s) : m.period (column m x) = x.val := by
  unfold column
  rw [Mark.period_rat,LinearEquiv.apply_symm_apply]
  rfl

variable [PreconnectedSpace (G.pt (Sp.pt σ))]
    (r : (single G.alg).Frames σ 1 n) (hb : r.b = m.betti)

include hb in
theorem on_basis (x : G.lattice s) (i : n) :
    (G.bettiRule s).Z (r.bc i) x = column m x i := by
  have h : ((G.bettiRule s).Z (r.b i) x : ℂ) = column m x i := by
    rw [hb,Mark.betti,← BettiRule.Q_inc,BettiRule.Q_basis_apply]
    rfl
  exact ((G.bettiRule s).Z_post (algebraMap ℚ ℂ).toAddMonoidHom _ _).trans h

include hb in
theorem pairing (x : G.lattice s) (w : n → ℂ) :
    column m x ⬝ᵥ w = (G.bettiRule s).Z (r.B w) x := by
  rw [dotProduct_comm,Frames.B_apply]
  simp only [dotProduct,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    on_basis m r hb,smul_eq_mul]

variable [Geo.Comparison]

include r hb in
theorem spans : Submodule.span ℂ (Set.range (column m)) = ⊤ := by
  apply dotPerp_injective
  rw [dotPerp_top]
  refine bot_unique fun w hw => ?_
  rw [Submodule.mem_bot]
  apply r.bijective_B.injective
  apply (G.bettiRule s).Z.injective
  rw [map_zero,map_zero]
  refine LinearMap.ext fun x => ?_
  rw [← pairing m r hb,dotProduct_comm,LinearMap.zero_apply]
  exact mem_dotPerp.mp hw _ (Submodule.subset_span ⟨x,rfl⟩)

include hb in
theorem extend_pairing (w : n → ℂ) (L : Dual ℂ (G.Lie s))
    (hw : ∀ v : G.lattice s, (G.bettiRule s).Z (r.B w) v = L v.val) (z : n → ℂ) :
    z ⬝ᵥ w = L (m.period z) := by
  have hz : z ∈ Submodule.span ℂ (Set.range (column m)) := spans m r hb ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x,rfl⟩ := hx
    rw [pairing m r hb,hw,period_column]
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct,hx,hy,map_add,map_add]
  | smul c x _ hx => rw [smul_dotProduct,hx,map_smul,map_smul]

variable [CharZero k] [Frames.PeriodBC]

/-- Betti coordinates of a k-rational invariant differential. -/
def form (ℓ : Dual k G.ratLie) : n → ℂ :=
  (r.period⁻¹).val *ᵥ (fun i => σ (r.d.repr (G.invariantD ℓ) i))

theorem form_period (ℓ : Dual k G.ratLie) :
    r.B (form r ℓ) = (single G.alg).period σ 1 (G.invariantD ℓ) := by
  rw [form,r.B_period_inv,r.D_repr]

include hb in
theorem form_pair (hg : G.AbVar) (ℓ : Dual k G.ratLie) (z : n → ℂ) :
    z ⬝ᵥ form r ℓ = extendDual s ℓ (m.period z) := by
  have := hg.smooth
  refine extend_pairing m r hb _ _ ?_ z
  intro v
  rw [form_period]
  exact Z_period_invariantD σ ℓ v

theorem dual_coord {I : Type} [DecidableEq I] [Finite I] (D : Basis I k G.ratLie) (i : I) :
    extendDual s (D.dualBasis i) = (extendBasis s D).coord i :=
  LinearMap.ext_on_range (G.span_extend s) fun x => by simp [Basis.coord_apply]

theorem separate {v w : G.Lie s}
    (h : ∀ ℓ : Dual k G.ratLie, extendDual s ℓ v = extendDual s ℓ w) : v = w := by
  let D := Module.finBasis k G.ratLie
  apply (extendBasis s D).equivFun.injective
  funext i
  have eq := h (D.dualBasis i)
  rw [dual_coord] at eq
  exact eq

include hb in
theorem kernel [Geo.Extraction] (hg : G.AbVar) :
    dotPerp (((single G.alg).F σ 1 1).comap r.B) = LinearMap.ker m.period := by
  have := hg.projective
  have := IsProjective.isQuasiProjective G.alg.π
  apply le_antisymm
  · intro z hz
    apply LinearMap.mem_ker.mpr
    apply separate
    intro ℓ
    rw [map_zero,← form_pair m r hb hg]
    apply mem_dotPerp.mp hz
    rw [Submodule.mem_comap,form_period]
    apply (single G.alg).period_mem_F
    rw [← hg.range_invariantD σ]
    exact LinearMap.mem_range_self _ _
  · intro z hz
    refine mem_dotPerp.mpr fun w hw => ?_
    obtain ⟨L,hL⟩ := Z_factor_F σ hg.toGood (x := r.B w) hw
    rw [extend_pairing m r hb w L hL,LinearMap.mem_ker.mp hz,map_zero]

end MRGeometry.Periods
#print axioms MRGeometry.Periods.spans
#print axioms MRGeometry.Periods.form_pair
#print axioms MRGeometry.Periods.kernel
