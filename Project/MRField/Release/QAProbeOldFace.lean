import MRField.Release.QAProbeNormalize
import MRField.Release.QAProbeReserve
import MRField.Release.QAProbeBatch

/-! The old coefficients are chosen before testing an additional prime.
They depend on the options of the face and the shift alone. The support
statement holds on all inertia elements, with all placements allowed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
namespace QAProbe
open MRField MRField.Sampling MRField.Orbit QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Interpolation
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l M : ℕ}

/-- Triviality of the Galois character at an arbitrary prolongation. -/
theorem character_at_inertia (χ : Character k) {q : Nat.Primes} (ρ : qbar →+* Qpbar q)
    (h : finPlace (Arch.number k) ρ ∉ Cond.ram (Arch.idele k χ))
    {g : GK (Arch.number k)} (hg : g ∈ inertiaAt (Arch.number k) ρ) :
    χ ((Arch.group k).symm g) = 1 := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  rw [Cond.mem_ram,not_not] at h
  obtain ⟨u,hu,rfl⟩ := hg
  exact (Match.unramified_iff ρ (GalChar.match_hecke (Arch.marks k χ))).mp h u hu

variable {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)

namespace Panel
variable (j : Fin l) (ht : t ≤ m) (side : Bool) (c₀ : Trace A p t)

/-- Select the alternatives at exactly S. -/
def face (anchor alt : F.Vertex) (S : Finset (Fin l)) : F.Vertex :=
  fun i => if i ∈ S then alt i else anchor i

theorem grid_face (Y : F.Matrix M) (u v : Fin l → Fin M) (S : Finset (Fin l)) :
    face F (F.corner Y u) (F.corner Y v) S = F.corner Y (vertex u v S) := by
  funext i
  by_cases hi : i ∈ S <;> simp [face,Experiment.Axes.Panel.corner,QAInterp.vertex,hi]

/-- Write the shifted representative as a function of a single vertex.
The auxiliary direction j supplies only the order proof. -/
def representative (z : F.Vertex) (g : SAV.GK k) : Trace A p t :=
  Coeff.pi p t • QAInterp.point A p t m side (F.χ z) g -
    scalar p t (signed side (F.χ z) (layer_order F j ht z) g)⁻¹ • actionOn A p t g c₀ + c₀

theorem matrix_point (Y : F.Matrix M) (u v : Fin l → Fin M) (S : Finset (Fin l)) (g : SAV.GK k) :
    representative F j ht side c₀ (F.corner Y (vertex u v S)) g =
      shiftedPoint A (matrixGrid F j ht Y) u v side c₀ S g := rfl

theorem representative_lc (z : F.Vertex) (n : ℕ) :
    IsLocallyConstant (fun g => (representative F j ht side c₀ z g).val n) :=
  shifted_level A (matrixGrid F j ht (M := 1) (fun i _ => z i)) (fun _ => 0) (fun _ => 0)
    side c₀ ∅ n

theorem representative_zero (z : F.Vertex) (g : SAV.GK k)
    (hg : QAInterp.Quiet A p g) (he : F.χ z g = 1) :
    representative F j ht side c₀ z g = 0 :=
  shifted_vanish A (matrixGrid F j ht (M := 1) (fun i _ => z i)) (fun _ => 0) (fun _ => 0)
    side c₀ ∅ g hg he

/-- The canonical integral coefficient, transported to the host group.
Even the fallback is defined using only this face. -/
def oldCoeff (anchor alt : F.Vertex) (g : GK (Arch.number k)) (H : Finset (Fin l)) :=
  divided (fun S => representative F j ht side c₀ (face F anchor alt S)
    ((Arch.group k).symm g)) H

theorem old_level (anchor alt : F.Vertex) (H : Finset (Fin l)) (n : ℕ) :
    IsLocallyConstant (fun g => (oldCoeff F j ht side c₀ anchor alt g H).val n) :=
  divided_level _ H n fun S _ =>
    (representative_lc F j ht side c₀ (face F anchor alt S) _).comp_continuous
      (Arch.continuous_back k)

theorem old_agree (anchor alt alt' : F.Vertex) (g : GK (Arch.number k)) (H : Finset (Fin l))
    (he : ∀ i ∈ H, alt i = alt' i) :
    oldCoeff F j ht side c₀ anchor alt g H = oldCoeff F j ht side c₀ anchor alt' g H := by
  unfold oldCoeff divided
  apply congrArg (unscale #H)
  unfold MRChecks.Raw.diff
  apply sum_congr rfl
  intro S hs
  have eq : face F anchor alt S = face F anchor alt' S := by
    funext i
    by_cases hi : i ∈ S
    · simp only [face,ite_eq_left hi,he i (mem_powerset.mp hs hi)]
    simp only [face,ite_eq_right hi]
  simp only [empty_union,eq]

/-- Use the evaluation line of panel_corner. No coefficient of the
missing vertex, and no further choice of an interpolant, enters the result. -/
theorem old_raw (Y : F.Matrix M) (u v : Fin l → Fin M)
    (raw : SAV.GK k → Finset (Fin l) → Trace A p t) (H : Finset (Fin l))
    (eq : ∀ g, ∀ S ⊆ H, eval (Coeff.pi p t) (raw g) S =
      shiftedPoint A (matrixGrid F j ht Y) u v side c₀ S g)
    (g : GK (Arch.number k)) :
    oldCoeff F j ht side c₀ (F.corner Y u) (F.corner Y v) g H =
      raw ((Arch.group k).symm g) H := by
  apply divided_eq
  intro S hs
  rw [eq _ _ hs,grid_face]
  rfl

theorem old_corner (Y : F.Matrix M) (u v : Fin l → Fin M)
    (raw : SAV.GK k → Finset (Fin l) → Trace A p t) {D : Finset (Fin l)} (out : j ∉ D)
    (eq : ∀ g, ∀ S ⊂ insert j D, eval (Coeff.pi p t) (raw g) S =
      shiftedPoint A (matrixGrid F j ht Y) u v side c₀ S g)
    (g : GK (Arch.number k)) {H : Finset (Fin l)} (hh : H ⊆ D) :
    oldCoeff F j ht side c₀ (F.corner Y u) (F.corner Y v) g H =
      raw ((Arch.group k).symm g) H :=
  old_raw F j ht side c₀ Y u v raw H (fun g S hs => eq g S
    (Finset.ssubset_of_subset_of_ssubset (hs.trans hh) (ssubset_insert out))) g

/-- The support only needs alternatives at indices of the coefficient. -/
def faceSupport (anchor alt : F.Vertex) (H : Finset (Fin l)) (w : Site k) : Prop :=
  w ∈ fixed F ∨ (∃ i, F.prime (anchor i) = w) ∨ (∃ i ∈ H, F.prime (alt i) = w)

theorem old_quiet (hs : badPlaces A p ⊆ s.S) (anchor alt : F.Vertex)
    (H : Finset (Fin l)) {q : Nat.Primes} (ρ : qbar →+* Qpbar q)
    (hout : ¬ faceSupport F anchor alt H (finPlace (Arch.number k) ρ))
    {g : GK (Arch.number k)} (hg : g ∈ inertiaAt (Arch.number k) ρ) :
    oldCoeff F j ht side c₀ anchor alt g H = 0 := by
  have hw : finPlace (Arch.number k) ρ ∉ fixed F := fun e => hout (.inl e)
  have hq := good_outside A p hs (w := finPlace (Arch.number k) ρ)
    (fun e => hw (.inl e)) q ρ rfl g hg
  apply divided_zero
  intro S hS
  apply representative_zero F j ht side c₀ _ _ hq
  apply character_at_inertia _ ρ _ hg
  apply outside_ram F _ _ hw
  intro i he
  by_cases hi : i ∈ S
  · rw [face,ite_eq_left hi] at he
    exact hout (.inr (.inr ⟨i,hS hi,he⟩))
  rw [face,ite_eq_right hi] at he
  exact hout (.inr (.inl ⟨i,he⟩))

theorem marked (D : Marks k) {i : Fin l} (v : F.OptionAt i) :
    optionInertia F (Arch.group k (D.τ (F.prime v))) :=
  .inr ⟨i,v,D.emb _,D.inside _⟩

end Panel
end QAProbe
#print axioms QAProbe.character_at_inertia
#print axioms QAProbe.Panel.grid_face
#print axioms QAProbe.Panel.matrix_point
#print axioms QAProbe.Panel.representative_lc
#print axioms QAProbe.Panel.representative_zero
#print axioms QAProbe.Panel.old_level
#print axioms QAProbe.Panel.old_agree
#print axioms QAProbe.Panel.old_raw
#print axioms QAProbe.Panel.old_corner
#print axioms QAProbe.Panel.old_quiet
#print axioms QAProbe.Panel.marked
