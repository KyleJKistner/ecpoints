import MRField.Release.QAInterpAlternative

/-! Local triviality of the other character ratios in the old, fresh and fixed tests. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 6400
namespace QAInterp.Cut
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d q h₀ b₀ : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event}
  {j : Fin l} {ht : t ≤ m}
  {Y : F.Matrix M} {u v : Fin l → Fin M} {J' : Finset (Fin l)} {side : Bool}
  {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
  {ρ : SAV.GK k →* Module.End (Coeff.O p t) V}
  {z : Finset (Fin l) → SAV.GK k → V} {shift : V}

variable {T : Cut (matrixGrid F j ht Y) u v side ρ z shift j J'}
  {inc : V →ₗ[Coeff.O p t] Trace A p t} (onT : T.OnTrace inc)
  (same : ∀ S ⊂ insert j J', F.color (F.corner Y (QAInterp.vertex u v S)) =
    F.color (F.corner Y (QAInterp.vertex u v ∅)))
local notation "π" => Coeff.pi p t
local notation "D" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "X" => shifted G₀ u v (actSign p t side) ρ z shift
variable {P : Type} [AddCommGroup P] [Module (Coeff.O p t) P]
    (reserve : bad A p ⊆ s.S)
    {sub : P →ₗ[Coeff.O p t] V} (inj : Function.Injective sub)
    {ρ' : SAV.GK k →* Module.End (Coeff.O p t) P}
variable {Z : QACorner.Facets (Coeff.pi p t) j J' (SAV.GK k) P}
  (R : T.Realizes sub ρ' h₀ Z)
variable {G : Type} (τ : G → SAV.GK k) (marks : Marks k)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
local notation "φ" => atVertex G₀ u v side
local notation "W" => fun S => F.corner Y (vertex u v S)

local notation "r₀" => QACorner.residue p t
include R

theorem Realizes.slope_zero (B : Finset (Fin l)) (i : Fin l) (hi : i ∉ B)
    (g : SAV.GK k) (eq : φ (insert i B) g = φ B g) : Z.a g i = 0 := by
  let χ := rot G₀ u v (actSign p t side)
  have he : χ (insert i B) g = χ B g := congrArg Inv.inv eq
  rw [show χ = _ from rfl,edge _ _ _ _ _ _ hi] at he
  have one : switch G₀ u v (actSign p t side) i g = 1 :=
    mul_right_cancel (he.trans (one_mul _).symm)
  rw [R.slope_eq,slope,one]
  apply mul_left_cancel₀ (pi_ne_zero p t)
  apply add_left_cancel (a := (1 : Coeff.O p t))
  rw [digit_eq,map_one,mul_zero,add_zero]

theorem Realizes.still_fixed (w : ↥(QAInterp.fixed F)) (loc : ∀ g, τ g ∈ dec marks w.val) :
    Z.still r₀ τ := by
  intro g i _
  rw [QACorner.Facets.digit,R.slope_zero ∅ i (notMem_empty _) _
    (fixed_action τ marks w loc _ _ g),map_zero]

include same in
theorem Realizes.only_changing (i : Fin l) (a : Fin M)
    (loc : ∀ g, τ g ∈ dec marks (F.prime (Y i a)))
    (B : Finset (Fin l)) (ha : vertex u v B i = a)
    (proper : ∀ w ∈ J', w ≠ i → w ∉ B ∧ insert w B ⊂ D) :
    Z.onlyAt r₀ τ i := by
  intro g w hw hne
  obtain ⟨out,hh⟩ := proper w hw hne
  have hb := Finset.ssubset_of_subset_of_ssubset (subset_insert _ _) hh
  have active : vertex u v (insert w B) i = a := by
    simpa only [vertex,mem_insert,hne.symm,false_or] using ha
  have eq := option_action (side := side) (ht := ht) same τ marks i a loc (insert w B) B hh hb active ha g
  rw [QACorner.Facets.digit,R.slope_zero B w out _ eq,map_zero]

include same in
theorem Realizes.only_lower (i : Fin l) (loc : ∀ g, τ g ∈ dec marks (F.prime (Y i (u i)))) :
    Z.onlyAt r₀ τ i := by
  apply R.only_changing same τ marks i (u i) loc ∅ (by simp [vertex])
  exact fun w hw _ => ⟨notMem_empty _,Finset.ssubset_of_subset_of_ssubset
    (insert_subset_iff.mpr ⟨hw,empty_subset _⟩) (ssubset_insert T.out)⟩

include same in
theorem Realizes.only_upper (i : Fin l) (hi : i ∈ J')
    (loc : ∀ g, τ g ∈ dec marks (F.prime (Y i (v i)))) :
    Z.onlyAt r₀ τ i := by
  apply R.only_changing same τ marks i (v i) loc {i} (by simp [vertex])
  exact fun w hw ne => ⟨by simpa using ne,Finset.ssubset_of_subset_of_ssubset
    (insert_subset_iff.mpr ⟨hw,singleton_subset_iff.mpr hi⟩) (ssubset_insert T.out)⟩

include same in
theorem Realizes.still_lower (loc : ∀ g, τ g ∈ dec marks (F.prime (Y j (u j)))) :
    Z.still r₀ τ :=
  fun g i hi => R.only_lower same τ marks j loc g i hi (fun he => T.out (he ▸ hi))

include same in
theorem Realizes.still_upper (many : 1 < #J')
    (loc : ∀ g, τ g ∈ dec marks (F.prime (Y j (v j)))) :
    Z.still r₀ τ := by
  have only : Z.onlyAt r₀ τ j := by
    apply R.only_changing same τ marks j (v j) loc {j} (by simp [vertex])
    intro w hw ne
    refine ⟨by simpa using ne,Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩⟩
    · exact insert_subset_iff.mpr ⟨mem_insert_of_mem hw,singleton_subset_iff.mpr (mem_insert_self _ _)⟩
    intro eq
    have hc := congrArg card eq
    rw [card_insert_of_notMem T.out,card_insert_of_notMem (show w ∉ ({j} : Finset _) by simpa using ne),
      card_singleton] at hc
    omega
  exact fun g i hi => only g i hi (fun he => T.out (he ▸ hi))

end QAInterp.Cut
#print axioms QAInterp.Cut.Realizes.slope_zero
#print axioms QAInterp.Cut.Realizes.still_fixed
#print axioms QAInterp.Cut.Realizes.only_lower
#print axioms QAInterp.Cut.Realizes.only_upper
#print axioms QAInterp.Cut.Realizes.still_lower
#print axioms QAInterp.Cut.Realizes.still_upper
