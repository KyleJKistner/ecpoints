import MRField.Release.QAInterpConsistency

/-! Inertia of the actual shifted coefficients on monochromatic rectangles. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel
variable {k : Type} [Field k] [NumberField k] {p m t l M n d : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (D : Marks k) (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (side : Bool)
  (lists : Bool → Fin d → SAV.GK k)
  (B : F.Rectangle M (recordPair D F n lists))
  (u v : Fin l → Fin M) (c₀ : Trace A p t)

local notation "G₀" => matrixGrid F j ht B.data
local notation "X₀" => values A G₀ u v side
local notation "X" => shifted G₀ u v (actSign p t side) (actionOn A p t) X₀ c₀

theorem omitted (good : ∀ w ∉ fixed F, Quiet A p (D.τ w))
    (S : Finset (Fin l)) (i : Fin l) (a : Fin M) (ha : vertex u v S i ≠ a) :
    X S (D.τ (B.site i a)) = 0 := by
  have hl := panel_local D F j ht (B.row u) side good B.data B.apart u v S
  have hg := actual_good A G₀ u v side _ _ _ _ S (B.hit _).2 hl
  exact shifted_zero A G₀ u v side X₀ c₀ _ _ (hl.2.2 i a ha).1
    (hl.2.2 i a ha).2 (hg.2.2.2 i a ha)

theorem site_equal (good : ∀ w ∉ fixed F, Quiet A p (D.τ w))
    (S T : Finset (Fin l)) (i : Fin l) (a : Fin M)
    (eq : vertex u v S i = vertex u v T i) :
    X S (D.τ (B.site i a)) - X T (D.τ (B.site i a)) ∈
      multiples (Coeff.pi p t) (n+1) (Trace A p t) := by
  by_cases ha : vertex u v S i = a
  · subst a
    let g := D.τ (B.site i (vertex u v S i))
    have hg : g ∈ dec D (B.site i (vertex u v S i)) :=
      by
        obtain ⟨a,ha,he⟩ := D.inside (B.site i (vertex u v S i))
        exact ⟨a,he⟩
    have he := agree D _ _ _ (B.same (vertex u v S) (vertex u v T) eq) g hg
    have ew : weight G₀ u v (actSign p t side) S g = weight G₀ u v (actSign p t side) T g :=
      congrArg (fun a : Indices p t => scalar p t a⁻¹)
        (signed_eq side ((G₀).order (vertex u v S)) ((G₀).order (vertex u v T)) g he)
    have recEq := congrFun (congrArg Prod.fst
      (congrFun (B.common (vertex u v S) (vertex u v T)).2 side)) i
    change (Submodule.Quotient.mk (X₀ S g) : Dig (Coeff.pi p t) n (Trace A p t)) =
      Submodule.Quotient.mk (X₀ T (D.τ (B.site i (vertex u v T i)))) at recEq
    rw [← eq] at recEq
    obtain ⟨y,hy⟩ := (Submodule.Quotient.eq _).mp recEq
    refine ⟨y,?_⟩
    change X S g - X T g = _
    rw [shifted,shifted,base,base,ew,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,
      ← smul_sub,hy,pow_succ' (Coeff.pi p t),mul_smul]
  rw [omitted D F j ht side lists B u v c₀ good S i a ha,
    omitted D F j ht side lists B u v c₀ good T i a (eq ▸ ha),sub_zero]
  exact Submodule.zero_mem _

/-- In the original trace lattice only the singleton of this direction
can contribute at its inertia element. -/
theorem inertia_coeff (good : ∀ w ∉ fixed F, Quiet A p (D.τ w))
    (H : Finset (Fin l)) (hn : #H ≤ n) (i : Fin l) (a : Fin M) (hi : H ≠ {i})
    (y : SAV.GK k → Trace A p t)
    (hy : diff X ∅ H = Coeff.pi p t ^ #H • y) :
    y (D.τ (B.site i a)) ∈ multiples (Coeff.pi p t) 1 (Trace A p t) := by
  let g := D.τ (B.site i a)
  obtain h0 | ⟨b,hb⟩ := H.eq_empty_or_nonempty
  · subst H
    rw [empty_diff,card_empty,pow_zero,one_smul] at hy
    rw [← hy]
    exact shifted_first A G₀ u v side X₀ c₀ _ _ (good _ (prime_out F (B.data i a)))
  obtain ⟨q,hq,ne⟩ : ∃ q ∈ H, q ≠ i := by
    by_contra! h
    exact hi (Finset.Subset.antisymm (fun q hq => mem_singleton.mpr (h q hq))
      (singleton_subset_iff.mpr ((h b hb) ▸ hb)))
  apply cancel (Coeff.pi p t) (fun S => X S g) (regular_tate _ _ _) H q hq
  · intro S _
    exact weaken _ (Nat.succ_le_succ hn) (site_equal D F j ht side lists B u v c₀ good
      (insert q S) S i a (by simp [vertex,ne.symm]))
  simpa only [diff,Finset.sum_apply,Pi.smul_apply] using congrFun hy g


/-- The singleton also vanishes if the active value is cancelled to one
digit by the shift. The multiplier is (character scalar − 1) / π, including
the sign appropriate to the chosen twist. -/
theorem normalized_coeff (good : ∀ w ∉ fixed F, Quiet A p (D.τ w))
    (i : Fin l) (a : Fin M)
    (norm : ∀ S ⊆ ({i} : Finset (Fin l)), vertex u v S i = a →
      let g := D.τ (B.site i a)
      X₀ S g - digit (rot G₀ u v (actSign p t side) S g) • c₀ ∈
        multiples (Coeff.pi p t) 1 (Trace A p t))
    (y : SAV.GK k → Trace A p t)
    (hy : diff X ∅ {i} = Coeff.pi p t • y) :
    y (D.τ (B.site i a)) ∈ multiples (Coeff.pi p t) 1 (Trace A p t) := by
  let g := D.τ (B.site i a)
  have hq : Quiet A p g := good _ (prime_out F (B.data i a))
  have h (S : Finset (Fin l)) (hs : S ⊆ {i}) :
      X S g ∈ multiples (Coeff.pi p t) (1+1) (Trace A p t) := by
    by_cases ha : vertex u v S i = a
    · obtain ⟨z,hz⟩ := norm S hs ha
      refine ⟨z,?_⟩
      change Coeff.pi p t • X₀ S g - weight G₀ u v (actSign p t side) S g •
        actionOn A p t g c₀ + c₀ = _
      rw [quiet_rep A g hq,weight,← digit_eq,add_smul,one_smul,mul_smul,
        pow_succ' (Coeff.pi p t) 1,mul_smul,← hz,smul_sub]
      abel
    rw [show X S g = 0 from omitted D F j ht side lists B u v c₀ good S i a ha]
    exact Submodule.zero_mem _
  apply final_digit _ (regular_tate _ _ _) (n := 1)
  have e := MRChecks.Raw.step X ∅ ∅ i (notMem_empty i)
  rw [empty_diff,empty_diff] at e
  have he : Coeff.pi p t • y = X {i} - X ∅ := hy.symm.trans e
  rw [pow_one]
  have e' : Coeff.pi p t • y (D.τ (B.site i a)) = X {i} g - X ∅ g := congrFun he g
  rw [e']
  exact Submodule.sub_mem _ (h _ (Finset.Subset.refl _)) (h _ (empty_subset _))

end QAInterp
#print axioms QAInterp.omitted
#print axioms QAInterp.site_equal
#print axioms QAInterp.inertia_coeff
#print axioms QAInterp.normalized_coeff
