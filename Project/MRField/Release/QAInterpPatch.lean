import MRField.Release.QAInterpOption

/-! Use option-specific markings in the palette. Any separated matrix
can be read with one Marks value, the original common lists, and exactly
the same colors on its corners. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace QAInterp
open MRField MRField.Orbit MRField.Sampling
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local Ray Primes Auxiliary Primes.Cells Finset
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p t m l M d n : ℕ} [hp : Fact p.Prime]
    {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
    {s : Setup h (p^(m+1))} {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
    {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
    {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
    {r : e.Axes l} (D : Marks k) (F : r.Panel e.event)

abbrev ByOption := ∀ j, F.OptionAt j → Marks k

variable (ht : t ≤ m) (E : ByOption F) (Y : F.Matrix M)
  (apart : ∀ j, Function.Injective (F.prime ∘ Y j))

def NormalOptions := ∀ j y, Normalized F ht y (E j y)

theorem choose_options
    (emb : ∀ j (y : F.OptionAt j), qbar →+* Qpbar (F.prime y).resPrime.val)
    (above : ∀ j y, finPlace (Arch.number k) (emb j y) = F.prime y) :
    ∃ E : ByOption F, NormalOptions F ht E ∧ ∀ j y, (E j y).emb (F.prime y) = emb j y := by
  choose D hd hn using fun j y => choose_option F ht y (emb j y) (above j y)
  exact ⟨D,hn,hd⟩

def indexed (q : Fin l × Fin M) := F.prime (Y q.1 q.2)

include apart in
theorem indexed_injective : Function.Injective (indexed F Y) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ hv
  have h : i = j := by
    by_contra h
    exact F.distinct _ _ h hv
  subst j
  exact Prod.ext rfl (apart i hv)

def atSite (w : Site k) : Marks k :=
  if h : ∃ q, indexed F Y q = w then E h.choose.1 (Y h.choose.1 h.choose.2) else D

def patch : Marks k where
  emb w := (atSite D F E Y w).emb w
  above w := (atSite D F E Y w).above w
  τ w := (atSite D F E Y w).τ w
  inside w := (atSite D F E Y w).inside w

include apart in
theorem atSite_indexed (j : Fin l) (u : Fin M) :
    atSite D F E Y (F.prime (Y j u)) = E j (Y j u) := by
  have h : ∃ q, indexed F Y q = F.prime (Y j u) := ⟨(j,u),rfl⟩
  have eq : h.choose = (j,u) := indexed_injective F Y apart h.choose_spec
  rw [atSite,dite_eq_left h,eq]

theorem atSite_fixed {w} (hw : w ∈ fixed F) : atSite D F E Y w = D := by
  rw [atSite,dite_eq_right]
  rintro ⟨q,rfl⟩
  exact prime_out F (Y q.1 q.2) hw

include apart in
theorem patch_tau (j : Fin l) (u : Fin M) :
    (patch D F E Y).τ (F.prime (Y j u)) = (E j (Y j u)).τ (F.prime (Y j u)) := by
  change (atSite D F E Y (F.prime (Y j u))).τ _ = _
  rw [atSite_indexed D F E Y apart]

include apart in
theorem patch_emb (j : Fin l) (u : Fin M) :
    (patch D F E Y).emb (F.prime (Y j u)) = (E j (Y j u)).emb (F.prime (Y j u)) := by
  change (atSite D F E Y (F.prime (Y j u))).emb _ = _
  rw [atSite_indexed D F E Y apart]

theorem patch_reads (read : ReadsOn D F) (ok : NormalOptions F ht E) :
    ReadsOn (patch D F E Y) F := by
  intro w hw
  change ReadsP p (atSite D F E Y w) w
  by_cases h : ∃ q, indexed F Y q = w
  · rw [atSite,dite_eq_left h]
    have he := h.choose_spec
    exact Eq.mp (congrArg (ReadsP p (E h.choose.1 (Y h.choose.1 h.choose.2))) he)
      (ok h.choose.1 (Y h.choose.1 h.choose.2)).1
  rw [atSite,dite_eq_right h]
  exact read w hw

def optionPair (n : ℕ) (lists : Bool → Fin d → SAV.GK k) (z : F.Vertex) :
    Paired A p t n l d := fun b =>
  (fun j => Submodule.Quotient.mk (point A p t m b (F.χ z) ((E j (z j)).τ (F.prime (z j)))),
   fun i => Submodule.Quotient.mk (point A p t m b (F.χ z) (lists b i)))

include apart in
theorem patch_pair (n : ℕ) (lists : Bool → Fin d → SAV.GK k) (w : Fin l → Fin M) :
    recordPair (patch D F E Y) F n lists (F.corner Y w) =
    optionPair F E n lists (F.corner Y w) := by
  funext b
  refine Prod.ext ?_ rfl
  funext j
  simp only [recordPair,paint,optionPair,Experiment.Axes.Panel.corner,patch_tau D F E Y apart]

theorem patch_lists (j : Fin l) (ref : F.Vertex) (reserve : bad A p ⊆ s.S)
    (read : ReadsOn D F) (ok : NormalOptions F ht E)
    {lists : Bool → Fin d → SAV.GK k} (valid : Lists D F j ht ref lists) :
    Lists (patch D F E Y) F j ht ref lists := by
  apply transfer_lists _ D F j ht ref reserve (patch_reads D F ht E Y read ok) _ valid
  intro w hw
  change (atSite D F E Y w).emb w = _
  rw [atSite_fixed D F E Y hw]

end QAInterp
#print axioms QAInterp.choose_options
#print axioms QAInterp.patch_emb
#print axioms QAInterp.patch_reads
#print axioms QAInterp.patch_pair
#print axioms QAInterp.patch_lists
