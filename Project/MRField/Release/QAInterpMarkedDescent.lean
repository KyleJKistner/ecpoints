import MRField.Release.QAInterpAtMarks
import MRField.Release.QACornerConjugate

/-! A single normalized inertia value detects vanishing of any
locally constant crossed cochain in a residual coefficient module.
This applies in particular to the entire old table. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
namespace QAInterp
open MRField MRChecks.Cochains
open OAI.NumberTheory.Transcendence Arith Arith.Local
open scoped Classical

section
variable {G V : Type} [Group G] [AddCommGroup V] [DistribMulAction G V]
    {x : G → V} (h : Crossed x)

include h in
theorem value_one : x 1 = 0 := by
  have e := h 1 1
  rw [one_mul,one_smul] at e
  exact add_left_cancel ((add_zero _).trans e).symm

def vanishing : Subgroup G where
  carrier := {g | x g = 0}
  one_mem' := value_one h
  mul_mem' {g u} hg hu := by
    change x (g*u) = 0
    rw [h,show x g = 0 from hg, show x u = 0 from hu,smul_zero,add_zero]
  inv_mem' {g} hg := by
    have e := h g⁻¹ g
    rw [inv_mul_cancel,value_one h,show x g = 0 from hg,smul_zero,add_zero] at e
    exact e.symm

include h in
theorem value_pow (a : G) (fix : ∀ v : V, a • v = v) (n : ℕ) :
    x (a^n) = n • x a := by
  induction n with
  | zero => rw [pow_zero,value_one h,zero_smul]
  | succ n ih => rw [pow_succ',h,fix,ih,succ_nsmul,add_comm]
end

variable {k : Type} [Field k] [NumberField k] {p : ℕ}
    {V : Type} [AddCommGroup V] [DistribMulAction (SAV.GK k) V]
    [Module (ZMod p) V] {x : SAV.GK k → V} {D : Marks k} {w : Site k}
    (read : ReadsP p D w) (h : Crossed x) (lc : IsLocallyConstant x)
    (fixed : ∀ g ∈ inertiaSet k (D.emb w), ∀ v : V, D.restrict w g • v = v)
    (mark : x (D.τ w) = 0)

include read h lc fixed mark

theorem read_all : Ambient.inertiaRegion (D.emb w) k ≤ vanishing h := by
  apply read _ (lc.isClopen_fiber 0).2 _ mark
  rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
  exact (value_pow h _ (fixed g hg) p).trans (ZModModule.char_nsmul_eq_zero p _)

theorem read_prolongation {ℓ : ℕ} [Fact ℓ.Prime] (e : qbar →+* Qpbar ℓ)
    (above : finPlace (Arch.number k) e = w)
    (g : localGal (Arch.number k) e) (hg : g ∈ inertiaSet k e) :
    x (QACorner.localMap (k := k) e g) = 0 := by
  have quiet : QACorner.Quiet {u | u ≠ w} x := by
    apply QACorner.quiet_of_prolongation _ h
    intro u hu
    have e : u = w := Classical.byContradiction hu
    subst u
    refine ⟨_,inferInstance,D.emb w,D.above w,fun a ha => ⟨?_,fixed a ha⟩⟩
    exact read_all read h lc fixed mark (in_inertia (D.emb w) a ha)
  exact quiet e (fun hx => hx above) g hg

end QAInterp
#print axioms QAInterp.value_one
#print axioms QAInterp.vanishing
#print axioms QAInterp.value_pow
#print axioms QAInterp.read_all
#print axioms QAInterp.read_prolongation
