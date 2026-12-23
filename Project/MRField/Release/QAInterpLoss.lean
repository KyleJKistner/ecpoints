import MRField.Release.QAInterpReadings

/-! Precision on the inertia of actual divided differences, at any base.
No value of the point cocycle at a missing upper vertex is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel
variable {k : Type} [Field k] [NumberField k] {p m t l M n d q : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (side : Bool)
  (E : ByOption F) (Y : F.Matrix M)

variable (u v : Fin l → Fin M) (c₀ : Trace A p t)
  (reserve : bad A p ⊆ s.S)
  (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
  (ok : NormalOptions F ht E)
  (lists : Bool → Fin d → SAV.GK k)
  (color : Paired A p t n l d)

local notation "X" => panelShift F j ht side Y u v
local notation "τ" => optionMark F E Y
local notation "Z" => fun S => F.corner Y (vertex u v S)

def ColoredFace (B H : Finset (Fin l)) : Prop :=
  ∀ S ⊆ H, F.favorable (Z (B ∪ S)) ∧ optionPair F E n lists (Z (B ∪ S)) = color

variable (B H : Finset (Fin l)) (face : ColoredFace F E Y u v lists color B H)
  (i : Fin l) (a : Fin M) (y : SAV.GK k → Trace A p t)

include reserve apart ok face in
theorem other_direction (ne : H.Nonempty) (other : H ≠ {i})
    (cost : #H + q ≤ n + 1)
    (hy : diff (X c₀) B H = Coeff.pi p t ^ #H • y) :
    y (τ i a) ∈ multiples (Coeff.pi p t) q (Trace A p t) := by
  obtain ⟨j',hj,hd⟩ : ∃ j' ∈ H, j' ≠ i := by
    by_contra! h
    obtain ⟨v,hv⟩ := ne
    exact other (Finset.Subset.antisymm (fun q hq => mem_singleton.mpr (h q hq))
      (singleton_subset_iff.mpr ((h v hv) ▸ hv)))
  apply switch_digits (fun S => X c₀ S (τ i a)) B H (regular_tate _ _ _) cost j' hj
  · intro S hS
    have sub := hS.trans (erase_subset _ _)
    have hs := face _ sub
    have ht' := face _ (insert_subset hj sub)
    exact same_reading F j ht side E Y u v c₀ reserve apart ok lists _ _ ht'.1 hs.1
      (ht'.2.trans hs.2.symm) i a (by simp only [vertex,mem_union,mem_insert,hd.symm,
        false_or])
  simpa only [diff,Finset.sum_apply,Pi.smul_apply] using congrFun hy (τ i a)

include reserve apart ok face in
theorem normalized_direction {q' : ℕ} (hq : q' ≤ n)
    (w : ShiftCode (Coeff.pi p t) q' (Trace A p t)) (hw : code q' color i = w)
    (cost : #H + q ≤ q' + 1)
    (hy : diff (X (shifts w side)) B H = Coeff.pi p t ^ #H • y) :
    y (τ i a) ∈ multiples (Coeff.pi p t) q (Trace A p t) := by
  apply diff_digits (fun S => X (shifts w side) S (τ i a)) B H (regular_tate _ _ _) cost
  · intro S hS
    exact normalized_reading F j ht side E Y u v reserve apart ok lists color
      hq _ (face S hS).1 (face S hS).2 i a w hw
  simpa only [diff,Finset.sum_apply,Pi.smul_apply] using congrFun hy (τ i a)

variable {V P : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup P] [Module (Coeff.O p t) P]
    {b₀ h₀ : ℕ}

include reserve apart ok face in
theorem recorded_loss
    (reg : regular (Coeff.pi p t) V)
    (f : Trace A p t →ₗ[Coeff.O p t] V) (inc : P →ₗ[Coeff.O p t] V)
    (hinj : Function.Injective inc)
    (inside : ∀ z : V, Coeff.pi p t ^ b₀ • z ∈ LinearMap.range inc)
    (scale : h₀ ≤ 2*b₀) (depth : recordingDepth l b₀ ≤ n)
    (z : P) (eq : f (y (optionMark F E Y i a)) = Coeff.pi p t ^ h₀ • inc z)
    (ne : H.Nonempty) (other : H ≠ {i})
    (hy : diff (X c₀) B H = Coeff.pi p t ^ #H • y) :
    z ∈ multiples (Coeff.pi p t) (l+3) P := by
  have le : #H ≤ l := by simpa using card_le_univ H
  have cost := (recorded_budget scale le).trans (Nat.succ_le_succ depth)
  have high := other_direction F j ht side E Y u v c₀ reserve apart ok lists color B H face
    i a y ne other cost hy
  exact scaled_digits (q := l+3) (h := h₀) reg f inc hinj inside
    (Nat.le_refl (h₀ + (l+3+b₀))) high eq

include reserve apart ok face in
theorem normalized_loss
    (reg : regular (Coeff.pi p t) V)
    (f : Trace A p t →ₗ[Coeff.O p t] V) (inc : P →ₗ[Coeff.O p t] V)
    (hinj : Function.Injective inc)
    (inside : ∀ z : V, Coeff.pi p t ^ b₀ • z ∈ LinearMap.range inc)
    (scale : h₀ ≤ 2*b₀) (depth : recordingDepth l b₀ ≤ n)
    (z : P) (eq : f (y (optionMark F E Y i a)) = Coeff.pi p t ^ h₀ • inc z)
    (w : ShiftCode (Coeff.pi p t) (shiftDepth b₀) (Trace A p t))
    (hw : code (shiftDepth b₀) color i = w)
    (hy : diff (X (shifts w side)) B H = Coeff.pi p t ^ #H • y) :
    z ∈ multiples (Coeff.pi p t) 1 P := by
  by_cases small : #H ≤ 1
  · have cost := (Nat.add_le_add_right small _).trans (shift_budget scale)
    have high := normalized_direction F j ht side E Y u v reserve apart ok lists color B H face
      i a y ((shift_available l b₀).trans depth) w hw cost hy
    exact scaled_digits (q := 1) (h := h₀) reg f inc hinj inside
      (Nat.le_refl (h₀+(1+b₀))) high eq
  have ne := card_pos.mp (show 0 < #H by omega)
  have other : H ≠ {i} := fun he => small (by simp [he])
  have high := recorded_loss F j ht side E Y u v (shifts w side) reserve apart ok lists color B H
    face i a y reg f inc hinj inside scale depth z eq ne other hy
  exact weaken (Coeff.pi p t) (show 1 ≤ l+3 by omega) high

end QAInterp
#print axioms QAInterp.other_direction
#print axioms QAInterp.normalized_direction
#print axioms QAInterp.recorded_loss
#print axioms QAInterp.normalized_loss
