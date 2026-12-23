import MRField.Release.QAProbeOldFace
import MRField.Release.QAProbeDigits

/-! Simultaneous observation of the normalized residual pairs in the real
panel. Choices are read only on the subset in question. A slot outside
the layout's active list has the zero coordinate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
namespace QAProbe
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

structure Reductions (A : SAV.AbVar k) (t : ℕ) (W : Plan p l Λ) where
  sign : Bool
  shift : Bool → Trace A p t
  left : Digit p t (MRField.Geom A) W.V
  right : Digit p t (MRField.Geom A) W.W

namespace Panel
variable (F) (W) (v : Fin 3 → F.Vertex)

/-- Alternative chosen by a row and a column of the doubled grid.
The choice outside J is ignored by every old coefficient. -/
def alternative (d : Boxes W) : F.Vertex := fun i =>
  if hi : i ∈ W.s.pads then (if d.1 ⟨i,hi⟩ then v 2 i else v 1 i)
  else if hj : i ∈ W.s.cells then (if d.2 ⟨i,hj⟩ then v 2 i else v 1 i)
  else v 0 i

theorem alternative_mem (d : Boxes W) (i : Fin l) :
    ∃ j, alternative F W v d i = v j i := by
  unfold alternative
  split
  · split <;> exact ⟨_,rfl⟩
  split
  · split <;> exact ⟨_,rfl⟩
  exact ⟨_,rfl⟩

theorem alternative_bits (H : Finset (Fin l)) {i : Fin l} (hi : i ∈ W.J) :
    alternative F W v (bits W.s.pads H,bits W.s.cells H) i =
      if i ∈ H then v 2 i else v 1 i := by
  by_cases h : i ∈ W.s.pads
  · simp [alternative,bits,h]
  have hc : i ∈ W.s.cells := mem_sdiff.mpr ⟨hi,h⟩
  simp [alternative,bits,h,hc]

theorem face_allowed (d : Boxes W) (H : Finset (Fin l)) (w : Site k)
    (hw : faceSupport F (v 0) (alternative F W v d) H w) : QAProbe.allowed F v w := by
  rcases hw with (hw|hw)|⟨i,hi⟩|⟨i,_,hi⟩
  · exact .inl hw
  · exact .inr (.inl hw)
  · exact .inr (.inr ⟨0,i,hi⟩)
  obtain ⟨j,he⟩ := alternative_mem F W v d i
  exact .inr (.inr ⟨j,i,he ▸ hi⟩)

/-- Restriction of the supplied site marks to the selected alternatives.
No inertia generator is needed outside the two strings. -/
def marksAt (D : Marks k) (a : Rows W) (i : Fin l) : GK (Arch.number k) :=
  if hi : i ∈ W.s.pads then
    Arch.group k (D.τ (F.prime (if a ⟨i,hi⟩ then v 2 i else v 1 i)))
  else 1

theorem marks_inertia (D : Marks k) (a : Rows W) (i : Fin l) :
    optionInertia F (marksAt F W v D a i) := by
  unfold marksAt
  split
  · exact marked F D _
  exact .inl rfl

def slotAlt (slot : Slots l) : F.Vertex := fun i =>
  if (i,true) ∈ slot then v 2 i else v 1 i

theorem cut_indices (c : Cols W) {H : Finset (Fin l)} (hh : H ⊆ W.s.cells) :
    (cut c H).image Prod.fst = H := by
  ext i
  constructor
  · rintro hi
    obtain ⟨_,hm,rfl⟩ := mem_image.mp hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp ha).2
  intro hi
  let q : ↥W.s.cells := ⟨i,hh hi⟩
  exact mem_image.mpr ⟨(i,c q),(MRChecks.Directions.mem c H q _).mpr ⟨hi,rfl⟩,rfl⟩

theorem cut_agree (d : Boxes W) {H : Finset (Fin l)} (hh : H ⊆ W.s.cells)
    (i : Fin l) (hi : i ∈ H) :
    alternative F W v d i = slotAlt F v (cut d.2 H) i := by
  have h := hh hi
  let q : ↥W.s.cells := ⟨i,h⟩
  have hc : (i,true) ∈ cut d.2 H ↔ d.2 q = true :=
    (MRChecks.Directions.mem d.2 H q _).trans (and_iff_right hi)
  simp only [alternative,dite_eq_right (mem_sdiff.mp h).2,dite_eq_left h,slotAlt,hc,q]

end Panel

namespace Reductions
open Panel
variable (R : Reductions A t W) (F) (j : Fin l) (ht : t ≤ m)

/-- The actual residual pair at one Galois element. -/
def pair (anchor alt : F.Vertex) (g : GK (Arch.number k)) (H : Finset (Fin l)) : Value W :=
  (R.left.read (oldCoeff F j ht R.sign (R.shift R.sign) anchor alt g H),
   R.right.read (oldCoeff F j ht (!R.sign) (R.shift (!R.sign)) anchor alt g H))

theorem pair_lc (anchor alt : F.Vertex) (H : Finset (Fin l)) :
    IsLocallyConstant fun g => R.pair F j ht anchor alt g H :=
  (R.left.locally _ (old_level F j ht _ _ anchor alt H _)).prodMk
    (R.right.locally _ (old_level F j ht _ _ anchor alt H _))

theorem pair_agree (anchor alt alt' : F.Vertex) (g : GK (Arch.number k)) (H : Finset (Fin l))
    (he : ∀ i ∈ H, alt i = alt' i) :
    R.pair F j ht anchor alt g H = R.pair F j ht anchor alt' g H := by
  unfold pair
  rw [old_agree F j ht R.sign _ anchor alt alt' g H he,
    old_agree F j ht (!R.sign) _ anchor alt alt' g H he]

theorem pair_quiet (hs : badPlaces A p ⊆ s.S) (anchor alt : F.Vertex)
    (H : Finset (Fin l)) {q : Nat.Primes} (ρ : qbar →+* Qpbar q)
    (hout : ¬ faceSupport F anchor alt H (finPlace (Arch.number k) ρ))
    {g : GK (Arch.number k)} (hg : g ∈ inertiaAt (Arch.number k) ρ) :
    R.pair F j ht anchor alt g H = 0 := by
  unfold pair
  rw [old_quiet F j ht R.sign _ hs anchor alt H ρ hout hg,
    old_quiet F j ht (!R.sign) _ hs anchor alt H ρ hout hg,R.left.zero,R.right.zero]
  rfl

variable (v : Fin 3 → F.Vertex)

/-- The true joint vector. Slot labels use false for the first
alternative and true for the second. -/
def joint (g : GK (Arch.number k)) : MRChecks.Layout.Vector W := fun slot =>
  if active W slot then
    R.pair F j ht (v 0) (slotAlt F v slot) g (slot.image Prod.fst)
  else 0

def span : Observation W := Submodule.span (ZMod p) (Set.range (R.joint F j ht v))

theorem joint_cut (g : GK (Arch.number k)) (d : Boxes W)
    (H : Finset (Fin l)) (hh : H ⊆ W.s.cells) :
    R.pair F j ht (v 0) (alternative F W v d) g H = R.joint F j ht v g (cut d.2 H) := by
  have ha : active W (cut d.2 H) := ⟨d.2,H,hh,rfl⟩
  rw [joint,ite_eq_left ha,cut_indices W d.2 hh]
  exact R.pair_agree F j ht _ _ _ _ _ (cut_agree F W v d hh)

theorem sheet_quiet (hs : badPlaces A p ⊆ s.S) (d : Boxes W)
    (H : Finset (Fin l)) {q : Nat.Primes} (ρ : qbar →+* Qpbar q)
    (hout : ¬ QAProbe.allowed F v (finPlace (Arch.number k) ρ))
    {g : GK (Arch.number k)} (hg : g ∈ inertiaAt (Arch.number k) ρ) :
    R.pair F j ht (v 0) (alternative F W v d) g H = 0 :=
  R.pair_quiet F j ht hs _ _ _ ρ (fun he => hout (face_allowed F W v d H _ he)) hg

end Reductions
end QAProbe
#print axioms QAProbe.Panel.alternative_mem
#print axioms QAProbe.Panel.alternative_bits
#print axioms QAProbe.Panel.face_allowed
#print axioms QAProbe.Panel.marks_inertia
#print axioms QAProbe.Panel.cut_indices
#print axioms QAProbe.Panel.cut_agree
#print axioms QAProbe.Reductions.pair_lc
#print axioms QAProbe.Reductions.pair_agree
#print axioms QAProbe.Reductions.pair_quiet
#print axioms QAProbe.Reductions.joint_cut
#print axioms QAProbe.Reductions.sheet_quiet
