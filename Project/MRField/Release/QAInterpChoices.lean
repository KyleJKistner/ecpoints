import MRField.Release.QAInterpPrepared

/-! The selected lists, including the default branch, are literally
unchanged on varying a reference vertex or the moving prolongations.
The paint at a vertex sees only its own options. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace QAInterp
open MRField MRField.Orbit MRField.Sampling
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local Ray Primes Auxiliary Primes.Cells Finset
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p t m l n d : ℕ} [hp : Fact p.Prime]
  {A : SAV.AbVar k}

omit [NumberField k] in
theorem conditions_on {V : Type} (places : V → Set (SAV.GK k))
    {φ ψ : V → SAV.GK k → Indices p t}
    (agree : ∀ v, ∀ g ∈ places v, φ v g = ψ v g) :
    conditions A places φ ≤ conditions A places ψ := by
  intro x hx i
  refine ⟨(hx i).1,fun v => ?_⟩
  obtain ⟨y,hy⟩ := (hx i).2 v
  exact ⟨y,fun g hg => by rw [← agree v g hg]; exact hy g hg⟩

variable {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
    {s : Setup h (p^(m+1))} {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
    {a b U ε : ℝ} {x i J : ℕ}
    {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
    {r : e.Axes l} (F : r.Panel e.event) (ht : t ≤ m)
    (j j' : Fin l) (v v' : F.Vertex) (D D' : Marks k)

theorem fixed_conditions (b : Bool) :
    conditions A (support D F) (fixedAction F j ht v b) =
    conditions A (support D F) (fixedAction F j' ht v' b) := by
  have eq (w) (g) (hg : g ∈ support D F w) :
      fixedAction F j ht v b w g = fixedAction F j' ht v' b w g :=
    signed_eq b (layer_order F j ht v) (layer_order F j' ht v') g (fixed_eq D F v v' w g hg)
  exact le_antisymm (conditions_on _ eq) (conditions_on _ fun w g hg => (eq w g hg).symm)

theorem same_lists (d : ℕ) :
    (Lists D F j ht v : (Bool → Fin d → SAV.GK k) → Prop) = Lists D F j' ht v' := by
  funext lists
  unfold Lists
  simp_rw [fixed_conditions F ht j j' v v' D]

private def pick (L : (Bool → Fin d → SAV.GK k) → Prop) :=
  if h : ∃ lists, L lists then h.choose else fun _ _ => 1

theorem chosen_same (d : ℕ) :
    chosenLists D F j ht v d = chosenLists D F j' ht v' d :=
  congrArg pick (same_lists F ht j j' v v' D d)

theorem chosen_marks (d : ℕ) (reserve : bad A p ⊆ s.S)
    (read : ReadsOn D F) (read' : ReadsOn D' F)
    (same : ∀ w ∈ fixed F, D.emb w = D'.emb w) :
    chosenLists D F j ht v d = chosenLists D' F j' ht v' d := by
  refine (chosen_same F ht j j' v v' D d).trans ?_
  have h : (Lists D F j' ht v' : (Bool → Fin d → SAV.GK k) → Prop) =
      Lists D' F j' ht v' := by
    funext lists
    exact propext ⟨transfer_lists D' D F j' ht v' reserve read' (fun w hw => (same w hw).symm),
      transfer_lists D D' F j' ht v' reserve read same⟩
  exact congrArg pick h

theorem panelLists_eq (d : ℕ) : panelLists F j ht v d = panelLists F j' ht v' d :=
  chosen_same F ht j j' v v' _ d

theorem option_color_eq (n d : ℕ) (E E' : ByOption F) (z : F.Vertex)
    (same : ∀ i, (E i (z i)).τ (F.prime (z i)) = (E' i (z i)).τ (F.prime (z i))) :
    optionColor F j ht v E n d z = optionColor F j' ht v' E' n d z := by
  unfold optionColor
  rw [panelLists_eq F ht j j' v v']
  funext b
  refine Prod.ext ?_ rfl
  funext i
  simp only [optionPair,same i]

end QAInterp
#print axioms QAInterp.fixed_conditions
#print axioms QAInterp.chosen_same
#print axioms QAInterp.chosen_marks
#print axioms QAInterp.option_color_eq
