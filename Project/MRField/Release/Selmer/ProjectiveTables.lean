import MRField.Release.Selmer.TraceExtension
import MRField.Release.Selmer.JetCoeff
import Mathlib.Algebra.Module.Projective

/-!
# Projective discrete-coefficient cochains

For an arbitrary field subspace of scalar functions, extend a basis
pointwise to a finite-dimensional algebra. The dual readings extend
on the entire table space and witness linear independence. The
argument makes no finiteness assumption on the domain or its basis.
The last section gives a free basis after the square-zero deformation.
-/

set_option autoImplicit false
open Module
noncomputable section
namespace Selmer.ProjectiveTables
open TraceExtension

section Admitted
variable {k X ι : Type*} [Field k] (A : Type*) [CommRing A] [Algebra k A]
    {V : Submodule k (X → k)} (b : Basis ι k V)

def basisVector (i : ι) : admitted A V :=
  ⟨simple (b i).val 1, simple_mem A (b i) 1⟩

theorem basisVector_independent [FiniteDimensional k A] :
    LinearIndependent A (basisVector A b) := by
  classical
  rw [linearIndependent_iff']
  intro s g h i hi
  let r := (coeff A (prolong (b.coord i))).comp (admitted A V).subtype
  have read (j : ι) : r (basisVector A b j) = if j = i then 1 else 0 := by
    change coeff A (prolong (b.coord i)) (simple (b j).val 1) = _
    rw [extends_simple, Basis.coord_apply, Basis.repr_self]
    by_cases hj : j = i
    · rw [if_pos hj, hj, Finsupp.single_eq_same, one_smul]
    · rw [if_neg hj, Finsupp.single_eq_of_ne (Ne.symm hj), zero_smul]
  have hr := congrArg r h
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi] at hr
  · simpa [map_smul, read] using hr
  · intro j _ hj
    simp [map_smul, read, hj]

theorem basisVector_span :
    ⊤ ≤ Submodule.span A (Set.range (basisVector A b)) := by
  let U := Submodule.span A (Set.range (basisVector A b))
  let T := U.map (admitted A V).subtype
  have contains (f : V) (z : A) : simple f.val z ∈ T := by
    induction b.mem_span f using Submodule.span_induction generalizing z with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      refine ⟨z • basisVector A b i, U.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩), ?_⟩
      funext x
      change z * ((b i).val x • (1 : A)) = (b i).val x • z
      simp [Algebra.smul_def, mul_comm]
    | zero =>
      have h : simple (0 : V).val z = 0 := by funext x; simp [simple]
      rw [h]
      exact T.zero_mem
    | add x y _ _ hx hy =>
      have h : simple (x+y).val z = simple x.val z + simple y.val z := by
        funext u; simp [simple, add_smul]
      rw [h]
      exact T.add_mem (hx z) (hy z)
    | smul a x _ hx =>
      have h : simple (a • x).val z = simple x.val (a • z) := by
        funext u; simp [simple, mul_smul, smul_comm a]
      rw [h]
      exact hx _
  have hT : admitted A V ≤ T := by
    apply Submodule.span_le.mpr
    rintro x ⟨f,z,rfl⟩
    exact contains _ _
  intro x _
  obtain ⟨y,hy,he⟩ := hT x.property
  have e : y = x := Subtype.ext he
  exact e ▸ hy

def admittedBasis [FiniteDimensional k A] : Basis ι A (admitted A V) :=
  Basis.mk (basisVector_independent A b) (basisVector_span A b)

theorem admitted_free [FiniteDimensional k A] (V : Submodule k (X → k)) :
    Module.Free A (admitted A V) :=
  Module.Free.of_basis (admittedBasis A (Module.Free.chooseBasis k V))

end Admitted

section Projective
variable {E M N ι : Type*} [CommRing E] [AddCommGroup M] [Module E M]
    [AddCommGroup N] [Module E N]
    {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module E (U i)]

def prodIso (X : Submodule E M) (Y : Submodule E N) :
    (↥X × ↥Y) ≃ₗ[E] (X.prod Y) where
  toFun x := ⟨(x.1.val,x.2.val),x.1.property,x.2.property⟩
  invFun p := (⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem prod (X : Submodule E M) (Y : Submodule E N)
    [Module.Projective E X] [Module.Projective E Y] : Module.Projective E (X.prod Y) :=
  Module.Projective.of_equiv (prodIso X Y)

def piIso (X : ∀ i, Submodule E (U i)) :
    (∀ i, ↥(X i)) ≃ₗ[E] (Submodule.pi Set.univ X) where
  toFun x := ⟨fun i => (x i).val, fun i _ => (x i).property⟩
  invFun x i := ⟨x.val i, x.property i (Set.mem_univ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pi_module [Fintype ι] (U : ι → Type*) [∀ i, AddCommGroup (U i)]
    [∀ i, Module E (U i)] [∀ i, Module.Projective E (U i)] :
    Module.Projective E (∀ i, U i) := by
  let e : (Π₀ i, U i) ≃ₗ[E] (∀ i, U i) := DirectSum.linearEquivFunOnFintype E ι U
  exact Module.Projective.of_equiv e

theorem pi [Fintype ι] (X : ∀ i, Submodule E (U i))
    [∀ i, Module.Projective E (X i)] : Module.Projective E (Submodule.pi Set.univ X) := by
  letI : Module.Projective E (∀ i, ↥(X i)) := pi_module _
  exact Module.Projective.of_equiv (piIso X)
end Projective

section JetFree
open DualNumber TrivSqZeroExt
variable (R W : Type*) [CommRing R] [AddCommGroup W] [Module R W]
    [Module.Free R W] [Module.Finite R W]

def pairDual {S : Type*} (a b : S) : S[ε] := (a,b)

omit [CommRing R] in
@[simp] theorem fst_pairDual (a b : R) : (pairDual a b).fst = a := rfl
omit [CommRing R] in
@[simp] theorem snd_pairDual (a b : R) : (pairDual a b).snd = b := rfl

/-- Both coordinates transform in the same old basis. -/
def jetIso : Jet.V R W ≃ₗ[R[ε]] (Module.Free.ChooseBasisIndex R W → R[ε]) :=
  let b := (Module.Free.chooseBasis R W).equivFun
  { toFun := fun w i => pairDual (b (Jet.fst w) i) (b (Jet.snd w) i)
    invFun := fun z => Jet.mk R (b.symm fun i => (z i).fst) (b.symm fun i => (z i).snd)
    left_inv := by
      intro w
      apply Jet.ext
      · exact b.symm_apply_apply (Jet.fst w)
      · exact b.symm_apply_apply (Jet.snd w)
    right_inv := by
      intro z
      funext i
      apply TrivSqZeroExt.ext
      · exact congrFun (b.apply_symm_apply (fun j => (z j).fst)) i
      · exact congrFun (b.apply_symm_apply (fun j => (z j).snd)) i
    map_add' := by
      intro x y
      funext i
      apply TrivSqZeroExt.ext <;> simp
    map_smul' := by
      intro r x
      funext i
      change _ = r * pairDual (b (Jet.fst x) i) (b (Jet.snd x) i)
      apply TrivSqZeroExt.ext <;> simp [smul_eq_mul, DualNumber.snd_mul] }

theorem jet_free : Module.Free R[ε] (Jet.V R W) :=
  Module.Free.of_equiv (jetIso R W).symm

theorem jet_finite : Module.Finite R[ε] (Jet.V R W) :=
  Module.Finite.equiv (jetIso R W).symm

end JetFree

end Selmer.ProjectiveTables

#print axioms Selmer.ProjectiveTables.admitted_free
#print axioms Selmer.ProjectiveTables.prod
#print axioms Selmer.ProjectiveTables.pi
#print axioms Selmer.ProjectiveTables.jet_free
#print axioms Selmer.ProjectiveTables.jet_finite
