import Selmer.PrimeAdvanceExposure

/-!
# Paying for exceptional completions once in an adaptive search

The exceptional set may depend on unrevealed draws. At each stage we
retain a whole history whenever it has any nonexceptional completion.
A lower estimate certified at that completion is applied to the whole
history. Within each block the observation at the next trial must
determine the observation at the previous one.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.PrimeWindow
open Trials
open scoped Classical

variable {Ω H : Type*} (P : Search Ω H) (bad : Ω → Prop)

/-- Only nestedness within one block is needed. -/
def Nested (s r : ℕ) : Prop :=
  ∀ i < s, ∀ j, j+1 < r → ∀ x y, P.seen i (j+1) x = P.seen i (j+1) y →
    P.seen i j x = P.seen i j y

/-- Each unfinished block is measured on full observation fibres until
the last exposure. -/
def frontier (r i j : ℕ) (x : Ω) : Prop :=
  P.pending r i j x ∧ ∃ y, ¬bad y ∧ (if j < r then P.seen i j y = P.seen i j x else y = x)

variable [Fintype Ω] (μ : Trials.Law Ω)

/-- The lower bound is required only at good witnesses. Its right and
left sides include *every* completion with the same observations. -/
def LowerOn (s r : ℕ) (b : ℚ) : Prop :=
  ∀ i < s, ∀ j < r, ∀ x, ¬bad x → P.pending r i j x → ¬(P.trial i j x).exceptional →
    b * μ.mass (fun y => P.seen i j y = P.seen i j x) ≤
      μ.mass (fun y => P.seen i j y = P.seen i j x ∧ (P.trial i j y).hit)

variable [Fintype H] {s r : ℕ} {b : ℚ}

theorem frontier_bound (adapt : P.Adapted s r) (nest : Nested P s r)
    (step : LowerOn P bad μ s r b) (hb : b ≤ 1)
    {i : ℕ} (hi : i < s) (j : ℕ) (hj : j ≤ r) :
    μ.mass (frontier P bad r i j) ≤ (1-b)^j := by
  induction j with
  | zero => rw [pow_zero]; exact μ.mass_le_one _
  | succ j ih =>
    have hlt : j < r := hj
    have old : ∀ x, frontier P bad r i (j+1) x → frontier P bad r i j x := by
      rintro x ⟨hx,y,hy,he⟩
      refine ⟨⟨hx.1,hx.2.1,fun c hc => hx.2.2 c (Nat.lt_succ_of_lt hc)⟩,y,hy,?_⟩
      rw [if_pos hlt]
      by_cases h : j+1 < r
      · exact nest i hi j h y x (by simpa only [if_pos h] using he)
      · rw [if_neg h] at he
        rw [he]
    let active := fun x => frontier P bad r i j x ∧ ¬(P.trial i j x).exceptional
    rw [pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((μ.mono (A := active) (fun _ hx => hx.1)).trans (ih hlt.le)) (sub_nonneg.mpr hb))
    apply μ.contract (P.seen i j) active _ (fun x => (P.trial i j x).hit) hb
    · exact fun _ hx => (hx.1.2.2 j (Nat.lt_succ_self j)).2
    · intro x y hx hxy
      obtain ⟨hp,z,hz,he⟩ := old x hx
      refine ⟨⟨P.pending_known adapt hi hlt hp hxy,z,hz,?_⟩,fun hy =>
        (hx.1.2.2 j (Nat.lt_succ_self j)).1.1 ((adapt i hi j hlt x y hxy).2.1.mpr hy)⟩
      rw [if_pos hlt] at he ⊢
      exact he.trans hxy
    · rintro x ⟨⟨hp,y,hy,he⟩,ok⟩
      rw [if_pos hlt] at he
      rw [← he]
      exact step i hi j hlt y hy (P.pending_known adapt hi hlt hp he.symm)
        (fun h => ok ((adapt i hi j hlt x y he.symm).2.1.mpr h))

theorem failure (adapt : P.Adapted s r) (nest : Nested P s r)
    (step : LowerOn P bad μ s r b) (hb : b ≤ 1)
    {target discard : Ω → Prop} (covers : P.Covers s r target (fun x => bad x ∨ discard x)) :
    μ.mass (fun x => bad x ∨ discard x ∨ (target x ∧ ¬P.found s r x)) ≤
      μ.mass bad + μ.mass discard + s * (1-b)^r := by
  let E := fun x => ¬bad x ∧ P.enter x ∧ ¬P.found s r x ∧ ¬P.interrupted s r x
  have aux : μ.mass E ≤ (s : ℚ) * (1-b)^r := by
    apply le_trans (μ.cover (Finset.range s) (fun i => frontier P bad r i r) ?_)
    · conv_rhs => rw [← nsmul_eq_mul,← Finset.card_range s,← Finset.sum_const]
      exact Finset.sum_le_sum (fun i hi =>
        frontier_bound P bad μ adapt nest step hb (Finset.mem_range.mp hi) _ le_rfl)
    · rintro x ⟨ok,hx,fail,he⟩
      obtain ⟨i,hi,hp⟩ := P.exhaust hx fail he
      exact ⟨i,Finset.mem_range.mpr hi,hp,x,ok,by simp⟩
  refine le_trans (μ.union (B := fun x => bad x ∨ discard x) (C := E) ?_)
    (add_le_add (μ.union (fun _ h => h)) aux)
  intro x hx
  by_cases h : bad x ∨ discard x
  · exact Or.inl h
  have h' := (hx.resolve_left (fun h' => h (Or.inl h'))).resolve_left (fun h' => h (Or.inr h'))
  obtain ⟨enter,ok⟩ := covers x h'.1 h
  exact Or.inr ⟨fun hb => h (Or.inl hb),enter,h'.2,ok⟩

end Selmer.PrimeWindow

#print axioms Selmer.PrimeWindow.frontier_bound
#print axioms Selmer.PrimeWindow.failure
