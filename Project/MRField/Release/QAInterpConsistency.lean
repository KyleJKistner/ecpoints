import MRField.Release.QAInterpSelect

/-! Switching an extra option preserves residual coefficients, and
measurements constant away from one direction have only singleton support. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace QAInterp
open MRChecks.Power MRChecks.Raw Finset
open MRField MRField.Orbit SAV
open scoped Classical
section
variable {ι R T G : Type} [DecidableEq ι] [CommRing R] [AddCommGroup T] [Module R T]
    (π : R) (X : Finset ι → T)

/-- The exact relation behind residual consistency. -/
theorem consistent (hr : regular π T) (B H : Finset ι) (i : ι) (hi : i ∉ H)
    (x y z : T) (hx : diff X B H = π^#H • x)
    (hy : diff X (insert i B) H = π^#H • y)
    (hz : diff X B (insert i H) = π^#(insert i H) • z) :
    y - x = π • z := by
  rw [step _ _ _ _ hi,hy,hx,← smul_sub,card_insert_of_notMem hi,pow_succ,mul_smul] at hz
  exact hr _ hz

/-- A recorded value depending on only coordinate i cancels at any index
containing a different coordinate. A spare digit permits division. -/
theorem cancel (hr : regular π T) (H : Finset ι) (j : ι) (hj : j ∈ H)
    (h : ∀ S ⊆ H.erase j, X (insert j S) - X S ∈ multiples π (#H+1) T)
    (y : T) (hy : diff X ∅ H = π^#H • y) : y ∈ multiples π 1 T := by
  apply final_digit π hr (n := #H)
  rw [← hy]
  have e := step X ∅ (H.erase j) j (notMem_erase _ _)
  rw [insert_erase hj] at e
  rw [e]
  simp only [diff,insert_union,empty_union,← sum_sub_distrib,← smul_sub]
  exact Submodule.sum_mem _ fun S hs =>
    (multiples π (#H+1) T).toAddSubgroup.zsmul_mem (h S (mem_powerset.mp hs)) _
end

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
    {p t : ℕ} [hp : Fact p.Prime]

omit [NumberField k] in
theorem quiet_rep (g : GK k) (hg : Quiet A p g) (x : Trace A p t) :
    actionOn A p t g x = x := by
  apply tower_ext
  intro i j
  rw [show actionOn A p t g = liftRep (pointAction A k) p t g from rfl,lift_val]
  have h (n : ℕ) : (delta p t (Geom A) ^ n) (x.val n) = 0 := by
    induction n with
    | zero => rw [pow_zero,AddMonoid.End.one_apply,x.prop.1]
    | succ n ih =>
      rw [pow_succ (delta p t (Geom A)),end_mul,← pi_smul,x.prop.2,ih]
  have r := ramified p t (pointAction A k) 1 (IsLocallyConstant.const (1 : Indices p t))
  have hv : (p^i) • (x.val i).val j = 0 :=
    congrFun (congrArg Subtype.val (r.killed (h i))) j
  apply hg _ i
  rw [smul_sub,← map_nsmul,hv,map_zero,sub_zero]

variable {m l M : ℕ} (F : Grid k p m t l M) (u v : Fin l → Fin M) (side : Bool)
    (x : Finset (Fin l) → GK k → Trace A p t) (c : Trace A p t)

theorem shifted_zero (S : Finset (Fin l)) (g : GK k) (quiet : Quiet A p g)
    (triv : atVertex F u v side S g = 1) (van : x S g = 0) :
    shifted F u v (actSign p t side) (actionOn A p t) x c S g = 0 := by
  have hw : weight F u v (actSign p t side) S g = 1 := by
    change scalar p t (atVertex F u v side S g)⁻¹ = 1
    rw [triv,inv_one,map_one]
  simp only [shifted,base,hw,quiet_rep A g quiet,van,smul_zero,one_smul,
    zero_sub,neg_add_cancel]

theorem shifted_first (S : Finset (Fin l)) (g : GK k) (quiet : Quiet A p g) :
    shifted F u v (actSign p t side) (actionOn A p t) x c S g ∈
      multiples (Coeff.pi p t) 1 (Trace A p t) := by
  refine ⟨x S g - digit (rot F u v (actSign p t side) S g) • c,?_⟩
  change Coeff.pi p t • x S g - weight F u v (actSign p t side) S g •
    actionOn A p t g c + c = _
  simp only [weight,← digit_eq,quiet_rep A g quiet,
    add_smul,one_smul,pow_one,mul_smul,smul_sub]
  abel

end QAInterp
#print axioms QAInterp.consistent
#print axioms QAInterp.cancel
#print axioms QAInterp.quiet_rep
#print axioms QAInterp.shifted_zero
#print axioms QAInterp.shifted_first
