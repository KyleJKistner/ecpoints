import MRField.Release.QAInterpAlternative

/-! The anchor and fresh inertia hypotheses in the two local tests of §6. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace QAInterp.Cut
open MRField MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open MRChecks.Action Finset SAV Filter
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p m t l M h e n q : ℕ} [hp : Fact p.Prime]
    {F : Grid k p m t l M} {u v : Fin l → Fin M} {b : Bool}
    {V P : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup P] [Module (Coeff.O p t) P]
    {ρ : GK k →* Module.End (Coeff.O p t) V}
    {x : Finset (Fin l) → GK k → V} {c : V}
    {j : Fin l} {J : Finset (Fin l)}
    {C : Cut F u v b ρ x c j J}
    {inc : P →ₗ[Coeff.O p t] V}
    {ρ' : GK k →* Module.End (Coeff.O p t) P}
local notation "π" => Coeff.pi p t
local notation "σ" => actSign p t b
local notation "D" => insert j J
local notation "X" => shifted F u v σ ρ x c

namespace Realizes
variable {Z : QACorner.Facets (Coeff.pi p t) j J (GK k) P}
    (R : C.Realizes inc ρ' h Z) {i : Fin l} {a : Fin M} {τ : GK k}
    {w : Dig (Coeff.pi p t) n V}
    (mark : C.Marked i a τ w)
    (inj : Function.Injective inc) (inside : ∀ z : V, Coeff.pi p t ^ e • z ∈ LinearMap.range inc)
local notation "γ" => actSign p t b (generator (p^(t+1)))
local notation "r" => representative w - digit γ • c
theorem singleton_eval (x : Finset (Fin l) → P) (i : Fin l) :
    eval π x {i} = eval π x ∅ + π • x {i} := by
  change eval π x (insert i ∅) = _
  rw [eval,sum_powerset_insert (notMem_empty i),powerset_empty,sum_singleton,sum_singleton]
  simp [eval]

include R mark inj

theorem omitted (S : Finset (Fin l)) (hs : S ⊂ D) (ha : vertex u v S i ≠ a) :
    eval π (Z.raw τ) S = 0 := by
  apply Scaled.cancel inc C.reg inj (h := h)
  rw [← R.proper τ S hs]
  obtain ⟨one,hz⟩ := mark.omitted S hs ha
  change π • x S τ - scalar p t (rot F u v σ S τ) • ρ τ c + c = 0
  rw [one,map_one,mark.fixed,hz,smul_zero,one_smul,zero_sub,neg_add_cancel]

theorem low_mark (sub : ({i} : Finset (Fin l)) ⊂ D) (ne : u i ≠ v i) :
    eval π (Z.raw τ) ∅ ∈ multiples π 1 P := by
  by_cases he : u i = a
  · have zero := R.omitted mark inj {i} sub (by simp [vertex,← he,ne.symm])
    rw [singleton_eval] at zero
    exact ⟨-Z.raw τ {i},by rw [pow_one,smul_neg]; exact eq_neg_of_add_eq_zero_left zero⟩
  have hz := R.omitted mark inj ∅ (Finset.ssubset_of_subset_of_ssubset (empty_subset _) sub)
    (by simpa [vertex] using he)
  rw [hz]
  exact Submodule.zero_mem _

include inside

theorem mark_agree (cost : h+(q+e) ≤ n+1)
    (S B : Finset (Fin l)) (hs : S ⊂ D) (hb : B ⊂ D)
    (same : vertex u v S i = vertex u v B i) :
    eval π (Z.raw τ) S - eval π (Z.raw τ) B ∈ multiples π q P := by
  have hx := Submodule.sub_mem _ (mark.close S hs) (mark.close B hb)
  simp only [vertex] at same
  rw [model_eval,model_eval,same,sub_sub_sub_cancel_right] at hx
  refine scaled_digits C.reg LinearMap.id inc inj inside cost hx ?_
  rw [LinearMap.id_apply,R.evaluation τ _ (Finset.ssubset_iff_subset_ne.mp hs).1,
    R.evaluation τ _ (Finset.ssubset_iff_subset_ne.mp hb).1,map_sub,smul_sub]

omit mark in
theorem old_silent (mark : C.Marked j a τ w)
    (depth : recordingDepth l e ≤ n) (scale : h ≤ 2*e)
    (many : J.Nonempty) (ne : u j ≠ v j) : Z.OldSilent τ := by
  have sub : ({j} : Finset (Fin l)) ⊂ D := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr (mem_insert_self _ _),?_⟩
    intro he
    have eq := congrArg card he
    rw [card_singleton,card_insert_of_notMem C.out] at eq
    exact many.card_pos.ne' (by omega)
  refine ⟨_,R.low_mark mark inj sub ne,fun S hs => ?_⟩
  have sz : #J ≤ l := by simpa using card_le_univ J
  have cost : h+(#J+1+e) ≤ n+1 := by unfold recordingDepth at depth; omega
  exact R.mark_agree mark inj inside cost S ∅
    (Finset.ssubset_of_subset_of_ssubset hs (ssubset_insert C.out))
    (Finset.ssubset_of_subset_of_ssubset (empty_subset _) sub)
    (by simp [vertex,notMem_mono hs C.out])

omit mark in
theorem fresh_two (mark : C.Marked j (v j) τ w)
    (depth : recordingDepth l e ≤ n) (scale : h ≤ 2*e)
    (norm : c = multiplier p t b • representative (truncate (shiftDepth e) w))
    (ne : u j ≠ v j) : eval π (Z.raw τ) {j} ∈ multiples π 2 P := by
  have hz := R.omitted mark inj ∅ (Finset.ssubset_iff_subset_ne.mpr
    ⟨empty_subset _,(insert_ne_empty _ _).symm⟩) (by simpa [vertex] using ne)
  obtain ⟨y,hy⟩ := R.mark_normalized mark inj inside depth scale norm {j}
    (singleton_subset_iff.mpr (mem_insert_self _ _))
  refine ⟨y,?_⟩
  rw [singleton_eval,hz,zero_add,hy,← mul_smul,← pow_succ']

end Realizes
end QAInterp.Cut
#print axioms QAInterp.Cut.Realizes.omitted
#print axioms QAInterp.Cut.Realizes.low_mark
#print axioms QAInterp.Cut.Realizes.mark_agree
#print axioms QAInterp.Cut.Realizes.old_silent
#print axioms QAInterp.Cut.Realizes.fresh_two
