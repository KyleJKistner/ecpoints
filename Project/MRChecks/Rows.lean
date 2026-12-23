import MRChecks.Evaluation
import MRChecks.Residual
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Local growth from linear data and restrictions to the fixed field

The allowed Frobenius elements can lie in a union of fibers. The rank
test is made separately for each realized prime and hence can use its
own unramified space, singular image and orthogonal pairing.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Rows
open MRChecks.Translation Module LinearMap

variable {p d : ℕ} [Fact p.Prime] {A J : Type}

structure Restrictions (F : J → A → Fin d → ZMod p) where
  G : Type
  H : Type
  [g : Group G]
  [h : Group H]
  φ : G →* H
  allowed : Set H
  e : A ≃ {g : G // φ g ∈ allowed}
  L : J → G → Fin d → ZMod p
  row : ∀ j a, F j a = L j (e a).val
  add : ∀ j g, g ∈ φ.ker → ∀ h, L j (g*h) = L j g + L j h
  ind : ∀ j (w : Fin d → ZMod p), (∀ g ∈ φ.ker, ∑ i, w i * L j g i = 0) → w = 0

attribute [instance] Restrictions.g Restrictions.h

theorem all {F : J → A → Fin d → ZMod p} (a : Restrictions F)
    (j : J) (v : Fin d → ZMod p) : v ∈ translations (F j) := by
  refine Evaluation.onto _ (a.L j) a.φ ?_ (a.ind j) v
  intro g hg
  have one := MonoidHom.mem_ker.mp hg
  let X := {g : a.G // a.φ g ∈ a.allowed}
  let s : Equiv.Perm X :=
    { toFun := fun x => ⟨g*x.val,by rw [map_mul,one,one_mul]; exact x.property⟩
      invFun := fun x => ⟨g⁻¹*x.val,by rw [map_mul,map_inv,one,inv_one,one_mul]; exact x.property⟩
      left_inv := fun x => Subtype.ext (inv_mul_cancel_left g x.val)
      right_inv := fun x => Subtype.ext (mul_inv_cancel_left g x.val) }
  refine ⟨a.e.trans (s.trans a.e.symm),?_⟩
  intro x
  rw [a.row,a.row,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact (a.add j g hg _).trans (add_comm _ _)

/-- E and E' are the global spaces before and after replacing one
unramified condition. U is the unramified quotient to be tested and V
the candidate singular image. A row is supplied for each scalar
annihilator test. When one extra unit of saving is charged, a row
tests nonzero localization on the dual side. -/
structure Change (v : J → Fin d → ZMod p) (r z next : ℝ) where
  E : Type
  E' : Type
  U : Type
  V : Type
  W : Type
  [e₀ : AddCommGroup E]
  [e₁ : AddCommGroup E']
  [u : AddCommGroup U]
  [v₁ : AddCommGroup V]
  [w : AddCommGroup W]
  [me₀ : Module (ZMod p) E]
  [me₁ : Module (ZMod p) E']
  [mu : Module (ZMod p) U]
  [mv : Module (ZMod p) V]
  [mw : Module (ZMod p) W]
  [fe₀ : FiniteDimensional (ZMod p) E]
  [fe₁ : FiniteDimensional (ZMod p) E']
  [fv : FiniteDimensional (ZMod p) V]
  loc : E →ₗ[ZMod p] U
  sing : E' →ₗ[ZMod p] V
  pair : V →ₗ[ZMod p] W
  compare : ker sing ≃ₗ[ZMod p] ker loc
  orth : ∀ a, pair (sing a) = 0
  before : r = finrank (ZMod p) E
  after : next = finrank (ZMod p) E'
  s : ℕ
  net : z = (finrank (ZMod p) V : ℝ) - finrank (ZMod p) U - s
  primal : ∀ χ : U →ₗ[ZMod p] ZMod p, χ ≠ 0 →
    ∃ j, ∀ i, ∃ a, χ (loc a) = v j i
  dual : s = 0 ∨ (s = 1 ∧ ∃ j, (∀ a, pair a = 0) → v j = 0)

attribute [instance] Change.e₀ Change.e₁ Change.u Change.v₁ Change.w Change.me₀
  Change.me₁ Change.mu Change.mv Change.mw Change.fe₀ Change.fe₁ Change.fv
variable {v : J → Fin d → ZMod p} {r z next : ℝ} (D : Change v r z next)

theorem full (ok : ∀ j, v j ≠ 0) : range D.loc = ⊤ := by
  apply top_unique
  intro x _
  by_contra nx
  obtain ⟨φ,nz,van⟩ := Submodule.exists_dual_map_eq_bot_of_notMem nx inferInstance
  obtain ⟨j,h⟩ := D.primal φ (fun h => nz (by simp [h]))
  apply ok j
  ext i
  obtain ⟨a,ha⟩ := h i
  have mem : φ (D.loc a) ∈ (range D.loc).map φ :=
    Submodule.mem_map_of_mem (mem_range_self _ _)
  rw [van,ha] at mem
  exact mem

theorem saving (ok : ∀ j, v j ≠ 0) : D.s ≤ finrank (ZMod p) (range D.pair) := by
  rcases D.dual with h|⟨h,j,detect⟩
  · rw [h]; exact Nat.zero_le _
  · have some : ∃ a, D.pair a ≠ 0 := not_forall.mp fun none => ok j (detect none)
    obtain ⟨a,ha⟩ := some
    have nz : Nontrivial (range D.pair) :=
      ⟨⟨⟨_,mem_range_self D.pair a⟩,0,fun e => ha (congrArg Subtype.val e)⟩⟩
    rw [h]
    exact finrank_pos_iff.mpr nz

include D in
theorem growth (ok : ∀ j, v j ≠ 0) : next ≤ r + z := by
  have base := Residual.one_step D.loc D.sing D.pair D.compare D.orth
  rw [full D ok,finrank_top] at base
  have total : finrank (ZMod p) D.E' + finrank (ZMod p) D.U + D.s ≤
      finrank (ZMod p) D.E + finrank (ZMod p) D.V :=
    (Nat.add_le_add_left (saving D ok) _).trans base
  have real : (finrank (ZMod p) D.E' : ℝ) + finrank (ZMod p) D.U + D.s ≤
      (finrank (ZMod p) D.E : ℝ) + finrank (ZMod p) D.V := by exact_mod_cast total
  linarith only [real,D.before,D.after,D.net]

end MRChecks.Rows
#print axioms MRChecks.Rows.growth
