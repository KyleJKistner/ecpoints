import MRField.ArrayOutput

/-! Additional bits on a triple of marked vertices. The same test works
at every tuple of indices, and unrelated queries of the input program
are retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace QAProbe.Record
open MRField.Arrays MRChecks.Tags MRChecks.Relabel Finset
open scoped Classical

variable {l : ℕ} {Γ Λ I : Type} {X : Fin l → Type}

abbrev Tags (l : ℕ) := Fin 3 → Vertex (Fin l)
abbrev Triple (X : Fin l → Type) := Fin 3 → ∀ i, X i

def lines (u : Tags l) : List (Tag (Fin l)) :=
  (univ : Finset (Fin 3 × Fin l)).toList.map fun a => (a.2,u a.1 a.2)

def pack (w : Triple X) : List (Sigma X) :=
  (univ : Finset (Fin 3 × Fin l)).toList.map fun a => ⟨a.2,w a.1 a.2⟩

theorem pack_inj : Function.Injective (pack (X := X)) := by
  intro y z he
  funext d i
  have h := List.map_inj_left.mp he (d,i) (mem_toList.mpr (mem_univ _))
  exact eq_of_heq (Sigma.mk.inj h).2

def get (u : Tags l) (v : Options X) : Triple X :=
  fun d i => v i (u d i)

theorem get_pack (u : Tags l) (v : Options X) :
    (lines u).map (entry v) = pack (get u v) := by
  rw [lines,List.map_map]
  rfl

def mask (u : Tags l) := (lines u).toFinset

theorem mem_mask (u : Tags l) (i : Fin l) (n : ℕ) :
    (i,n) ∈ mask u ↔ ∃ d, u d i = n := by
  simp only [mask,lines,List.mem_toFinset,List.mem_map,mem_toList,mem_univ,true_and]
  constructor
  · rintro ⟨⟨d,j⟩,e⟩
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    exact ⟨d,h⟩
  rintro ⟨d,h⟩
  exact ⟨(d,i),Prod.ext rfl h⟩

def bit (n : ℕ) (u : Tags l) : Set (Records l Γ Λ) :=
  {ω | (ω (query n (lines u))).bit = true}

theorem test_bit (n : ℕ) (u : Tags l) :
    bit (Γ := Γ) (Λ := Λ) n u ∈ tests _ _ (mask u) :=
  coordinate (query n (lines u)) {y : Output Γ Λ | y.bit = true}

variable (code : I ↪ ℕ) (ask : I → Triple X → Prop) (m : Marking X Γ Λ)

/-- A common block of numbered predicates, leaving the vertex and face
fields unchanged. The code type may itself be a disjoint union. -/
def install : Marking X Γ Λ where
  paint := m.paint
  blank := m.blank
  value := m.value
  test n xs := if n ∈ Set.range code then
    decide (∃ t w, code t = n ∧ pack w = xs ∧ ask t w)
    else m.test n xs

theorem unchanged (n : ℕ) (h : n ∉ Set.range code) :
    (install code ask m).test n = m.test n := by
  funext xs
  simp only [install,ite_eq_right h]

/-- A statement about the test field alone lets this block coexist with
any other language that reserves its numbers. -/
def Stores : Prop := ∀ t w, (m.test (code t) (pack w) = true ↔ ask t w)

theorem stores_install : Stores code ask (install code ask m) := by
  intro t w
  simp only [install,ite_eq_left (Set.mem_range_self t),decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,e,h,hv⟩
    obtain rfl := code.injective e
    obtain rfl := pack_inj h
    exact hv
  exact fun hw => ⟨t,w,rfl,rfl,hw⟩

variable {code ask m}

theorem Stores.read (h : Stores code ask m) (B : (∀ i, X i) → Prop) (t : I)
    (u : Tags l) (v : Options X) :
    (m.rules B).record v ∈ bit (code t) u ↔ ask t (get u v) := by
  change m.test (code t) ((lines u).map (entry v)) = true ↔ _
  rw [get_pack]
  exact h t _

theorem Stores.restrict {J : Type} (h : Stores code ask m) (ι : J ↪ I) :
    Stores (ι.trans code) (fun j => ask (ι j)) m := fun j => h (ι j)

/-- The clopen event on the abstract record space can be transported
along any direction-preserving relabeling. -/
theorem moved_bit (n : ℕ) (u : Tags l) (σ : Perm (Fin l)) (dir : Directions σ)
    (ω : Records l Γ Λ) :
    readAfter σ ω ∈ bit n u ↔ ω ∈ bit n (fun d => move σ (u d)) := by
  have he : (lines u).map σ = lines (fun d => move σ (u d)) := by
    rw [lines,lines,List.map_map]
    apply List.map_congr_left
    rintro ⟨d,i⟩ _
    exact (tag dir (u d) i).symm
  change (ω (query n ((lines u).map σ))).bit = true ↔ _
  rw [he]
  rfl

end QAProbe.Record
#print axioms QAProbe.Record.pack_inj
#print axioms QAProbe.Record.get_pack
#print axioms QAProbe.Record.mem_mask
#print axioms QAProbe.Record.test_bit
#print axioms QAProbe.Record.unchanged
#print axioms QAProbe.Record.stores_install
#print axioms QAProbe.Record.Stores.read
#print axioms QAProbe.Record.Stores.restrict
#print axioms QAProbe.Record.moved_bit
