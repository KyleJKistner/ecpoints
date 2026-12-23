import MRField.Release.QAProbeRead

/-! Listing the unmarked old grids. Only the tested direction can collide. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace QAProbe
open MRField MRField.Sampling MRField.Sampling.Experiment.Axes.Panel
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Sites MRField.Euler
open MRField.Primes.Cells MRField.Symbols Local Finset IntermediateField
open MRChecks.Layout MRChecks.Cochains
open scoped Classical

variable {k : Type} [Field k] [NumberField k]
  {L K : IntermediateField ℚ ℂ} [NumberField L] [NumberField K] {h : Arch.number k ≤ L}
  {n p : ℕ} [Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {a b U ε : ℝ} {x i J l t B : ℕ} {E : Character k → Prop}
  {e : Experiment s c E x U a b i J ε} {r : e.Axes l}
  {P : e.Vector → Prop} (F : r.Panel P)
  {Λ : Type} {W : Plan p l Λ}

theorem single_degree {z : Fin l} (w : F.OptionAt z) : (F.prime w).f = 1 := by
  obtain ⟨u,he,hd⟩ := (kind_at (zero_lt_one.trans_le e.scale.lower) w.val.prop.1).2.2.1
  change w.val.val.1.f = 1
  rw [← he]
  exact Primes.downstairs _ _ hd

theorem direction {z j : Fin l} (w : F.OptionAt z) (y : F.OptionAt j)
    (he : (F.prime w).resPrime = (F.prime y).resPrime) : z = j := by
  apply r.order.injective
  rw [← (F.raised w).2,← (F.raised y).2,norm_one (single_degree F w),
    norm_one (single_degree F y),he]

theorem fresh {z : Fin l} (v : Fin t → F.Vertex) (w : F.OptionAt z)
    (hne : ∀ d, (F.prime (v d z)).resPrime ≠ (F.prime w).resPrime) :
    (F.prime w).resPrime ∉ support F v := by
  intro hw
  rcases mem_union.mp hw with he | he
  · exact (F.shield z).untouched w.val he
  obtain ⟨⟨d,j⟩,_,hj⟩ := mem_image.mp he
  obtain ⟨j',rfl⟩ := r.index.surjective j
  cases j' with
  | inl j =>
    change (r.combine (F.rest,fun u => (v d u).val) (r.pos j)).val.1.resPrime = _ at hj
    rw [r.selected] at hj
    have eq := direction F (v d j) w hj
    subst j
    exact hne d hj
  | inr u =>
    change (r.combine (F.rest,fun i => (v d i).val) (r.fixed u)).val.1.resPrime = _ at hj
    rw [r.constant] at hj
    exact (r.retained F.rest z).distinct (single_degree F w) (F.raised w).1 (F.raised w).2 u hj

/-- The three old columns, with the anchor substituted at the tested index.
These are unmarked, hence available before making a menu. -/
def doubled (z : Fin l) (anchor first second : F.Vertex) : Fin 3 → F.Vertex :=
  ![anchor, Function.update first z (anchor z), Function.update second z (anchor z)]

theorem doubled_at (z : Fin l) (anchor first second : F.Vertex) (d : Fin 3) :
    doubled F z anchor first second d z = anchor z := by
  fin_cases d <;> simp [doubled]

theorem fresh_doubled {z : Fin l} (anchor first second : F.Vertex) (w : F.OptionAt z)
    (hne : (F.prime (anchor z)).resPrime ≠ (F.prime w).resPrime) :
    (F.prime w).resPrime ∉ support F (doubled F z anchor first second) :=
  fresh F _ w fun d => by rw [doubled_at]; exact hne

namespace Catalogue

/-- A family can include several plans, auxiliary parameters and different
precision bounds, indexed before the experiment is pointed. -/
def ofFamily {Z : Type} [Finite Z] (h : K ≤ L) {W : Z → Plan p l Λ}
    (T : ∀ j, Archive (W j) (GK K)) (bound : Z → ℕ)
    (hb : ∀ j, (T j).Bounded (bound j)) : Catalogue L :=
  let _ := Fintype.ofFinite Z
  list (fun j => (T j).entry h (hb j)) (fun j => Archive.bound (W j) (bound j))

omit [NumberField K] [NumberField L] in
theorem in_family {Z : Type} [Finite Z] (h : K ≤ L) {W : Z → Plan p l Λ}
    (T : ∀ j, Archive (W j) (GK K)) (bound : Z → ℕ)
    (hb : ∀ j, (T j).Bounded (bound j)) (j : Z) :
    (ofFamily h T bound hb).contains ((T j).entry h (hb j)) (Archive.bound (W j) (bound j)) :=
  ⟨j,rfl,rfl⟩

/-- Keep only eligible unmarked grids. The type of eligible grids may be empty. -/
abbrev OldGrid (t : ℕ) (Γ : Type) (ok : (Fin t → F.Vertex) → Γ → Prop) :=
  {w : (Fin t → F.Vertex) × Γ // ok w.1 w.2}

variable {Γ : Type} [Finite Γ] {ok : (Fin t → F.Vertex) → Γ → Prop}
    (T : OldGrid F t Γ ok → Archive W (GK (Arch.number k)))
    (hb : ∀ j, (T j).Bounded B)

theorem finite_grids : Finite (OldGrid F t Γ ok) := by
  have : ∀ j, Finite (F.OptionAt j) := F.option_finite
  unfold OldGrid Experiment.Axes.Panel.Vertex
  infer_instance

def oldMenu (hb : ∀ j, (T j).Bounded B) : Catalogue L :=
  let _ := finite_grids (ok := ok) F
  ofFamily (W := fun _ => W) h T (fun _ => B) hb

theorem ready (j : OldGrid F t Γ ok)
    (lc : (T j).ContinuousSheets)
    (inert : ∀ a i, optionInertia F ((T j).τ a i))
    (unr : (T j).Unramified (allowed F j.val.1)) :
    (T j).ReadyAt F (oldMenu F T hb) B t :=
  ⟨hb j,⟨j,rfl,rfl⟩,lc,inert,j.val.1,unr⟩

end Catalogue
end QAProbe
#print axioms QAProbe.fresh_doubled
#print axioms QAProbe.Catalogue.in_family
#print axioms QAProbe.Catalogue.ready
