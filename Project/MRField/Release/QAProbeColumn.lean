import MRField.Release.QAProbeDesign

/-! Compute an old digit directly from the characterwise values on a
face, including the selected constituent lattice and arbitrary scale.
A displacement by one extra power never affects the old digit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
namespace QAProbe.Native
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

open Panel
local notation "G₀" => GK (Arch.number k)

open MRChecks.Power MRChecks.Raw
variable {V U R : Type} [AddCommGroup V] [AddCommGroup U]
    [Module (Coeff.O p t) V] [Module (Coeff.O p t) U] [AddCommGroup R]

structure Column (F : r.Panel e.event) (V U R : Type) [AddCommGroup V] [AddCommGroup U]
    [Module (Coeff.O p t) V] [Module (Coeff.O p t) U] [AddCommGroup R] where
  val : F.Vertex → SAV.GK k → V
  h : ℕ
  inc : U →ₗ[Coeff.O p t] V
  inj : Function.Injective inc
  regular : MRChecks.Power.regular (Coeff.pi p t) V
  red : U →+ R
  kill : ∀ u, red (Coeff.pi p t • u) = 0

namespace Column
variable (C₀ : Column F V U R) (u v : F.Vertex) (I : Finset (Fin l))
local notation "π" => Coeff.pi p t

def raw : SAV.GK k → V := diff (fun S => C₀.val (face F u v S)) ∅ I

def decode (r : ℕ) (x : V) : R :=
  if h : ∃ y, x = π^(r+C₀.h) • C₀.inc y then C₀.red h.choose else 0

theorem decode_eq (r : ℕ) {x : V} {y : U} (eq : x = π^(r+C₀.h) • C₀.inc y) :
    C₀.decode r x = C₀.red y := by
  have h : ∃ y, x = π^(r+C₀.h) • C₀.inc y := ⟨y,eq⟩
  rw [decode,dite_eq_left h]
  exact congrArg C₀.red (C₀.inj (C₀.regular _ (h.choose_spec.symm.trans eq)))

theorem decode_zero (r : ℕ) : C₀.decode r 0 = 0 := by
  exact (C₀.decode_eq r (y := 0) (by simp)).trans (map_zero _)

theorem decode_add (r : ℕ) (x : V) (y : U) :
    C₀.decode r (x + π^(r+1+C₀.h) • C₀.inc y) = C₀.decode r x := by
  have hp : π^(r+1+C₀.h) • C₀.inc y = π^(r+C₀.h) • C₀.inc (π • y) := by
    rw [map_smul,show r+1+C₀.h = r+C₀.h+1 by omega,pow_succ π,mul_smul]
  rw [hp]
  by_cases h : ∃ a, x = π^(r+C₀.h) • C₀.inc a
  · obtain ⟨a,ha⟩ := h
    rw [C₀.decode_eq r (y := a + π • y) (by rw [map_add,smul_add,ha]),
      C₀.decode_eq r ha,map_add,C₀.kill,add_zero]
  have no : ¬ ∃ a, x + π^(r+C₀.h) • C₀.inc (π • y) = π^(r+C₀.h) • C₀.inc a := by
    rintro ⟨a,ha⟩
    exact h ⟨a - π • y,by rw [map_sub,smul_sub,← ha,add_sub_cancel_right]⟩
  rw [decode,decode,dite_eq_right no,dite_eq_right h]

def coeff (g : G₀) (I : Finset (Fin l)) : R :=
  C₀.decode #I (C₀.raw u v I ((Arch.group k).symm g))

def Fits : Prop := ∀ g, ∃ y, C₀.raw u v I g = π^(#I+C₀.h) • C₀.inc y

theorem agree (w : F.Vertex) (g : G₀) (same : ∀ i ∈ I, v i = w i) :
    C₀.coeff u v g I = C₀.coeff u w g I := by
  have he : C₀.raw u v I = C₀.raw u w I := by
    unfold raw diff
    apply sum_congr rfl
    intro S hs
    have e : face F u v S = face F u w S := by
      funext j
      by_cases h : j ∈ S
      · simp [face,h,same j (mem_powerset.mp hs h)]
      simp [face,h]
    simp only [empty_union,e]
  rw [coeff,coeff,he]

theorem displacement {o : Fin l} (ho : o ∉ I) :
    C₀.raw u v (insert o I) = C₀.raw (face F u v {o}) v I - C₀.raw u v I := by
  unfold raw
  rw [step _ _ _ _ ho]
  apply congrArg (· - _)
  unfold diff
  apply sum_congr rfl
  intro S _
  have eq : face F u v (insert o ∅ ∪ S) = face F (face F u v {o}) v S := by
    funext j
    by_cases h : j ∈ S <;> simp [face,h]
  simp only [empty_union,eq]

theorem extra {o : Fin l} (ho : o ∉ I) (fit : C₀.Fits u v (insert o I)) (g : G₀) :
    C₀.coeff (face F u v {o}) v g I = C₀.coeff u v g I := by
  obtain ⟨y,e⟩ := fit ((Arch.group k).symm g)
  rw [C₀.displacement u v I ho,Pi.sub_apply,card_insert_of_notMem ho] at e
  rw [coeff,coeff,sub_eq_iff_eq_add'.mp e,C₀.decode_add]

end Column
end QAProbe.Native
#print axioms QAProbe.Native.Column.decode_eq
#print axioms QAProbe.Native.Column.decode_zero
#print axioms QAProbe.Native.Column.decode_add
#print axioms QAProbe.Native.Column.agree
#print axioms QAProbe.Native.Column.displacement
#print axioms QAProbe.Native.Column.extra
