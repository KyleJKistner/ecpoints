import MRField.Arch
import MRField.Ray
import OAI.NumberTheory.Transcendence.Arith.CFT.GalMatch
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# Finiteness with fixed ramification and finite abelian coefficients
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 540000
namespace MRField.Ray
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local
open scoped Classical
variable {L : IntermediateField ℚ ℂ} [NumberField L]
    {n : ℕ} (S : Finset (FinPlace L))

def characters (n : ℕ) : Set (GalChar L) :=
  {χ | χ^n = 1 ∧ ∀ v ∉ S, χ.IsUnramified v}

theorem finite_characters (hn : n ≠ 0) : (characters S n).Finite := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  let T := Set.range (Place.inf (K := L)) ∪ Place.fin '' (S : Set (FinPlace L))
  have ht : T.Finite := (Set.finite_range _).union (S.finite_toSet.image _)
  apply ((finite hn ht).preimage (heckeEquiv (K := L)).injective.injOn).subset
  rintro χ ⟨ho,hu⟩
  apply (membership _ _).mpr
  refine ⟨?_,by rw [← map_pow,ho,map_one]⟩
  rw [Hecke.tail_le_ker_iff _ _ fun v => Or.inl ⟨v,rfl⟩,heckeEquiv_apply]
  intro v hv
  exact ((GalChar.match_hecke χ).isUnramified_iff v).mp (hu v (fun h => hv (.inr ⟨v,h,rfl⟩)))

variable {V : Type} [CommGroup V] [Finite V]

def supported (V : Type) [CommGroup V] : Set (GK L →* V) :=
  {f | IsLocallyConstant f ∧ ∀ v ∉ S, inertiaGroup v ≤ f.ker}

def testChar (f : supported S V) (t : V →* (↥qbar)ˣ) : GalChar L where
  toMonoidHom := (Units.coeHom _).comp (t.comp f.val)
  isOpen_ker := f.prop.1 (t ⁻¹' (Units.val ⁻¹' {(1 : qbar)}))

omit [Finite V] in
theorem test_mem (f : supported S V) (t : V →* (↥qbar)ˣ) :
    testChar S f t ∈ characters S (Monoid.exponent V) := by
  constructor
  · apply CFT.Char.ext
    intro g
    rw [Char.pow_apply]
    change (t (f.val g) : qbar) ^ _ = 1
    exact congrArg Units.val ((map_pow t (f.val g) (Monoid.exponent V)).symm.trans
      ((congrArg t (Monoid.pow_exponent_eq_one (f.val g))).trans (map_one t)))
  intro v hv g hg
  change (t (f.val g) : qbar) = 1
  rw [show f.val g = 1 from f.prop.2 v hv hg,map_one,Units.val_one]

theorem finite_supported (V : Type) [CommGroup V] [Finite V] : (supported S V).Finite := by
  have := (finite_characters S (NeZero.ne (Monoid.exponent V))).to_subtype
  have : Finite (V →* (↥qbar)ˣ) := Finite.of_equiv V
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity V (↥qbar)).some.symm.toEquiv
  let f : supported S V → (V →* (↥qbar)ˣ) → characters S (Monoid.exponent V) :=
    fun z t => ⟨_,test_mem S z t⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  apply (CommGroup.forall_apply_eq_apply_iff (M := ↥qbar) V).mp
  intro t
  exact Units.ext (DFunLike.congr_fun (congrArg Subtype.val (congrFun h t)) g)

end MRField.Ray
#print axioms MRField.Ray.finite_supported
