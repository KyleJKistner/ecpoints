
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import OAI.NumberTheory.Transcendence.Arith.CFT.CharPowers
import OAI.NumberTheory.ShaAV.Statement.Galois

/-!
# Put an arbitrary number field into the character correspondence

The character input in CFT is a subgroup of Gal(Qbar/Q). We identify it
with the entire absolute Galois group acting on the geometric points.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace MRField.Arch
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT
open Filter Topology

variable (k : Type) [Field k] [NumberField k]

def iso : AlgebraicClosure k ≃ₐ[ℚ] qbar := by
  have : IsAlgClosure ℚ (AlgebraicClosure k) :=
    ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ k _⟩
  exact IsAlgClosure.equiv ℚ _ _

def hom : k →ₐ[ℚ] qbar := (iso k).toAlgHom.comp (IsScalarTower.toAlgHom ℚ k _)
def number : IntermediateField ℚ ℂ := ((hom k).fieldRange).map qbar.val

instance : NumberField (number k) := by
  have : NumberField ((hom k).fieldRange) :=
    NumberField.of_ringEquiv _ _ (AlgEquiv.ofInjective (hom k) (hom k).injective).toRingEquiv
  exact numberField_map _ _

theorem base_iff (g : GQ) : g ∈ GK (number k) ↔ ∀ x : k, g (hom k x) = hom k x := by
  rw [number, GK_map]
  exact ⟨fun h x => ((hom k).fieldRange.mem_fixingSubgroup_iff g).mp h _ ⟨x,rfl⟩,
    fun h => ((hom k).fieldRange.mem_fixingSubgroup_iff g).mpr (by
      rintro _ ⟨x,rfl⟩
      exact h x)⟩

def down (g : GK (number k)) : SAV.GK k where
  __ := ((iso k).symm.autCongr g.val).toRingEquiv
  commutes' x := by
    change (iso k).symm (g.val (hom k x)) = _
    rw [(base_iff k _).mp g.property x]
    exact (iso k).symm_apply_apply _

def group : SAV.GK k ≃* (GK (number k)) where
  toFun g := ⟨(iso k).autCongr (g.restrictScalars ℚ), (base_iff k _).mpr (by
    intro x
    change iso k (g ((iso k).symm (iso k (algebraMap k _ x)))) = iso k (algebraMap k _ x)
    rw [AlgEquiv.symm_apply_apply, g.commutes])⟩
  invFun := down k
  left_inv g := by
    ext x
    change (iso k).symm (iso k (g ((iso k).symm (iso k x)))) = g x
    simp only [AlgEquiv.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    change iso k ((iso k).symm (g.val (iso k ((iso k).symm x)))) = _
    simp only [AlgEquiv.apply_symm_apply]
  map_mul' g h := by
    apply Subtype.ext
    exact (iso k).autCongr.map_mul (g.restrictScalars ℚ) (h.restrictScalars ℚ)

theorem continuous_group : Continuous (group k) := by
  apply Continuous.subtype_mk
  apply continuous_krull_iff.mpr
  intro x _ i
  filter_upwards [eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic (R := k) ((iso k).symm x)) i] with y hy
  exact congrArg (iso k) hy

theorem continuous_back : Continuous (group k).symm := by
  apply continuous_krull_iff.mpr
  intro x _ i
  have t : Tendsto (fun j : GK (number k) => j.val) (𝓝 i) (𝓝 i.val) :=
    continuous_subtype_val.tendsto _
  filter_upwards [t.eventually (eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (iso k x)) i.val)] with y hy
  exact congrArg (iso k).symm hy

def marks : CFT.Char (SAV.GK k) ≃* GalChar (number k) where
  toFun χ := χ.comp (group k).symm.toMonoidHom (continuous_back k)
  invFun ψ := ψ.comp (group k).toMonoidHom (continuous_group k)
  left_inv χ := CFT.Char.ext fun g => congrArg χ ((group k).symm_apply_apply g)
  right_inv ψ := CFT.Char.ext fun g => congrArg ψ ((group k).apply_symm_apply g)
  map_mul' _ _ := CFT.Char.ext fun _ => rfl

/-- The arithmetic construction uses global reciprocity, including its
existence half. No choice of a faithful generator of a cyclic field is
needed to define this isomorphism. -/
def idele : CFT.Char (SAV.GK k) ≃* Hecke (number k) := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  exact (marks k).trans heckeEquiv

theorem order (χ : CFT.Char (SAV.GK k)) : orderOf (idele k χ) = orderOf χ :=
  orderOf_injective (idele k).toMonoidHom (idele k).injective χ

end MRField.Arch
#print axioms MRField.Arch.idele
