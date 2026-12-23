import MRField.Release.Bridge.ProcyclicRelativeKernel
import OAI.NumberTheory.Transcendence.Arith.CFT.Field

/-!
# The field of a locally constant cyclic character

Use the character into the algebraic numbers given by tateChar. Its
kernel is unchanged. This fixes the same field for relative restriction
in cohomology and for the class-field-theory calculations.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Function Filter Selmer.Primitive
open scoped Topology

variable {K L : IntermediateField ℚ ℂ} {p : ℕ}
  (y : GK K →* Multiplicative (ZMod p)) (hy : LC₁ (𝓝) y)

/-- Any locally constant cyclic character has an open kernel. -/
theorem open_kernel (hy : LC₁ (𝓝) y) : IsOpen (y.ker : Set (GK K)) :=
  ((IsLocallyConstant.iff_eventually_eq _).mpr hy).isOpen_fiber 1

theorem lc_iff_open : LC₁ (𝓝) y ↔ IsOpen (y.ker : Set (GK K)) :=
  ⟨open_kernel y,fun h => (IsLocallyConstant.iff_eventually_eq _).mp
    (CFT.Char.locallyConstant_aux y h)⟩

/-- The same character in the codomain used for class field theory. -/
def galCharacter : CFT.GalChar K where
  toFun g := tateChar p (y g).toAdd
  map_one' := by rw [map_one]; exact AddChar.map_zero_eq_one _
  map_mul' g h := by
    rw [map_mul]
    exact AddChar.map_add_eq_mul _ _ _
  isOpen_ker :=
    (((IsLocallyConstant.iff_eventually_eq _).mpr hy).comp
      (fun a => tateChar p a.toAdd)).isOpen_fiber 1

@[simp] theorem galCharacter_apply (g : GK K) :
    galCharacter y hy g = tateChar p (y g).toAdd := rfl

variable [NeZero p]

theorem galCharacter_kernel : (galCharacter y hy).ker = y.ker := by
  apply SetLike.ext
  intro g
  change tateChar p (y g).toAdd = 1 ↔ g ∈ y.ker
  rw [← AddChar.map_zero_eq_one (tateChar p),(injective_tateChar p).eq_iff]
  exact Relative.in_kernel


variable [NumberField K]

theorem fixed_kernel : GKrel K (galCharacter y hy).H = y.ker :=
  (galCharacter y hy).GKrel_H.trans (galCharacter_kernel y hy)

omit [NumberField K] in
theorem galCharacter_order (sur : Surjective y) : orderOf (galCharacter y hy) = p := by
  rw [(galCharacter y hy).orderOf_eq (galCharacter y hy).finiteIndex_ker,
    galCharacter_kernel,Subgroup.index_ker,MonoidHom.range_eq_top.mpr sur,Subgroup.card_top]
  change Nat.card (ZMod p) = p
  exact Nat.card_zmod p

theorem fixed_finrank (sur : Surjective y) : Module.finrank K (galCharacter y hy).H = p :=
  (galCharacter y hy).finrank_H.trans (galCharacter_order y hy sur)

section Local
variable {ℓ : ℕ} [Fact ℓ.Prime]

omit [NumberField K] [NeZero p] in
theorem lc_local (ι : qbar →+* Qpbar ℓ) (hy : LC₁ (𝓝) y) :
    LC₁ (𝓝) (y.comp (resK K ι)) :=
  fun g => (continuous_resK K ι).continuousAt (hy (resK K ι g))

theorem fixed_local_kernel (ι : qbar →+* Qpbar ℓ) :
    (y.comp (resK K ι)).ker = (localGal (galCharacter y hy).H ι).subgroupOf (localGal K ι) := by
  apply SetLike.ext
  intro g
  change resK K ι g ∈ y.ker ↔ _
  rw [← fixed_kernel y hy]
  rfl

end Local
end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.galCharacter_kernel
#print axioms ECPoints.Global.Procyclic.fixed_finrank
#print axioms ECPoints.Global.Procyclic.fixed_local_kernel
