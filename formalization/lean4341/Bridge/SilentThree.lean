import Selmer.GroupLaw
import Selmer.Scalar
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The three cosets in SL₂(F₃)

A concrete character onto the cyclic group of order three, its
commutator kernel, and the exact number of silent elements in each fibre.
The finite checks run in the kernel on four entries. The statements use
Mathlib's group with its usual matrix multiplication and vector action.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2048
noncomputable section
open Matrix
open scoped Matrix
namespace ECPoints.SilentThree
abbrev F := ZMod 3
abbrev M := Matrix.SpecialLinearGroup (Fin 2) F
abbrev Row := F × F × F × F
def det (w : Row) := w.1 * w.2.2.2 - w.2.1 * w.2.2.1
def tr (w : Row) := w.1 + w.2.2.2
def mul (w z : Row) : Row :=
  (w.1*z.1 + w.2.1*z.2.2.1, w.1*z.2.1 + w.2.1*z.2.2.2,
   w.2.2.1*z.1 + w.2.2.2*z.2.2.1, w.2.2.1*z.2.1 + w.2.2.2*z.2.2.2)
/-- The quotient coordinate. On a nonidentity unipotent, use the
upper off-diagonal entry when nonzero and minus the lower one otherwise.
Multiplication by minus the trace gives the same class after negation. -/
def c (w : Row) := -(tr w) * if w.2.1 = 0 then -w.2.2.1 else w.2.1
abbrev S := {w : Row // det w = 1}

def inv (w : Row) : Row := (w.2.2.2,-w.2.1,-w.2.2.1,w.1)

def bracket (w z : Row) := mul (mul (mul w z) (inv w)) (inv z)

theorem row_add : ∀ w z : S, c (mul w.val z.val) = c w.val + c z.val := by
  decide +kernel

theorem row_derived : ∀ w : S, c w.val = 0 → ∃ x y : S, bracket x.val y.val = w.val := by
  decide +kernel

theorem row_fixed : ∀ w : S, tr w.val ≠ 2 ↔
    ∀ a b : F, w.val.1*a+w.val.2.1*b = a →
      w.val.2.2.1*a+w.val.2.2.2*b = b → a = 0 ∧ b = 0 := by
  decide +kernel

theorem row_silent : Fintype.card {w : S // tr w.val ≠ 2} = 15 := by
  decide +kernel

theorem row_coset : ∀ v : F, Fintype.card {w : S // c w.val = v ∧ tr w.val ≠ 2} =
    if v = 0 then 7 else 4 := by
  decide +kernel

theorem row_size : ∀ v : F, Fintype.card {w : S // c w.val = v} = 8 := by
  decide +kernel

def entries (A : M) : Row := (A.val 0 0,A.val 0 1,A.val 1 0,A.val 1 1)

def coords : M ≃ S where
  toFun A := ⟨entries A, (det_fin_two A.val).symm.trans A.property⟩
  invFun w := ⟨!![w.val.1,w.val.2.1;w.val.2.2.1,w.val.2.2.2],
    by rw [det_fin_two]; exact w.property⟩
  left_inv A := by
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv w := by rfl

theorem entries_inj : Function.Injective entries :=
  fun _ _ he => coords.injective (Subtype.ext he)

theorem entries_mul (A B : M) : entries (A * B) = mul (entries A) (entries B) := by
  simp only [entries,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,mul]

theorem entries_inv (A : M) : entries A⁻¹ = inv (entries A) := by
  simp only [entries,SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  rfl

def quotient : M →* Multiplicative F where
  toFun A := Multiplicative.ofAdd (c (entries A))
  map_one' := by
    apply Multiplicative.toAdd.injective
    change c (entries 1) = 0
    simp [entries, c, SpecialLinearGroup.coe_one]
  map_mul' A B := by
    change Multiplicative.ofAdd (c (entries (A * B))) = _
    rw [entries_mul, show c (mul (entries A) (entries B)) = _ from row_add (coords A) (coords B)]
    rfl

theorem quotient_ker : quotient.ker = Selmer.Scalar.derived M := by
  apply le_antisymm
  · intro A hA
    have hc : c (coords A).val = 0 :=
      congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hA)
    obtain ⟨x,y,he⟩ := row_derived _ hc
    obtain ⟨U,rfl⟩ := coords.surjective x
    obtain ⟨V,rfl⟩ := coords.surjective y
    have he' : Selmer.Scalar.comm U V = A := by
      apply entries_inj
      simp only [Selmer.Scalar.comm,entries_mul,entries_inv]
      exact he
    rw [← he']
    exact Selmer.Scalar.comm_mem U V
  · exact fun _ h => MonoidHom.mem_ker.mpr (Selmer.Scalar.fixes_abelian h quotient)


/-- Width zero for the natural action on column vectors. -/
def Silent (A : M) := ∀ v : Fin 2 → F, A.val *ᵥ v = v → v = 0

theorem silent_iff (A : M) : Silent A ↔ tr (coords A).val ≠ 2 := by
  rw [row_fixed]
  change Silent A ↔ ∀ a b : F, A.val 0 0*a+A.val 0 1*b = a →
      A.val 1 0*a+A.val 1 1*b = b → a = 0 ∧ b = 0
  constructor
  · intro h a b ha hb
    have e : A.val *ᵥ ![a,b] = ![a,b] := by
      funext i
      fin_cases i
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using ha
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hb
    exact ⟨congrFun (h _ e) 0,congrFun (h _ e) 1⟩
  · intro h v hv
    have he := h (v 0) (v 1)
      (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hv 0))
      (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hv 1))
    funext i
    fin_cases i
    · exact he.1
    · exact he.2

theorem quotient_iff (A : M) (v : Multiplicative F) :
    quotient A = v ↔ c (coords A).val = v.toAdd :=
  Multiplicative.toAdd.injective.eq_iff.symm

theorem order : Nat.card M = 24 := by
  rw [Nat.card_congr coords,Nat.card_eq_fintype_card]
  decide +kernel

theorem silent_card : Nat.card {A : M // Silent A} = 15 := by
  rw [Nat.card_congr (coords.subtypeEquiv (q := fun w => tr w.val ≠ 2) silent_iff),
    Nat.card_eq_fintype_card]
  exact row_silent

theorem coset_card (v : Multiplicative F) : Nat.card {A : M // quotient A = v} = 8 := by
  rw [Nat.card_congr (coords.subtypeEquiv (q := fun w => c w.val = v.toAdd)
    (fun A => quotient_iff A v)),Nat.card_eq_fintype_card]
  exact row_size _

theorem quotient_onto : Function.Surjective quotient := by
  intro v
  obtain ⟨⟨A,hA⟩⟩ := Nat.card_pos_iff.mp (show 0 < Nat.card {A : M // quotient A = v} by
    rw [coset_card]; decide) |>.1
  exact ⟨A,hA⟩

theorem coset_silent (v : Multiplicative F) :
    Nat.card {A : M // quotient A = v ∧ Silent A} = if v = 1 then 7 else 4 := by
  rw [Nat.card_congr (coords.subtypeEquiv (q := fun w => c w.val = v.toAdd ∧ tr w.val ≠ 2)
    (fun A => and_congr (quotient_iff A v) (silent_iff A))),Nat.card_eq_fintype_card,row_coset]
  rfl

/-- Every subgroup containing all commutators has order eight or is
the entire group. No enumeration of subgroups is required. -/
theorem containing_derived (D : Subgroup M) (h : Selmer.Scalar.derived M ≤ D) :
    D = quotient.ker ∨ D = ⊤ := by
  rw [← quotient_ker] at h
  by_cases he : D ≤ quotient.ker
  · exact Or.inl (le_antisymm he h)
  right
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp he
  have h₀ : quotient x ≠ 1 := mt MonoidHom.mem_ker.mpr hx'
  have hg : ∀ a b : Multiplicative F, a ≠ 1 → b = 1 ∨ b = a ∨ b = a⁻¹ := by
    decide +kernel
  apply top_unique
  intro y _
  rcases hg (quotient x) (quotient y) h₀ with hy|hy|hy
  · exact h (MonoidHom.mem_ker.mpr hy)
  · have hi : x⁻¹ * y ∈ D := h (MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,hy,inv_mul_cancel]))
    simpa using D.mul_mem hx hi
  · have hi : x * y ∈ D := h (MonoidHom.mem_ker.mpr (by rw [map_mul,hy,mul_inv_cancel]))
    simpa using D.mul_mem (D.inv_mem hx) hi

end ECPoints.SilentThree
#print axioms ECPoints.SilentThree.quotient_ker
#print axioms ECPoints.SilentThree.quotient_onto
#print axioms ECPoints.SilentThree.order
#print axioms ECPoints.SilentThree.silent_card
#print axioms ECPoints.SilentThree.coset_silent
#print axioms ECPoints.SilentThree.containing_derived
