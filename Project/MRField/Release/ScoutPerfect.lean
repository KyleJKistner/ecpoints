import MRField.Release.ScoutDescend
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# All characters are realized

Duality of finite commutative groups over an algebraically closed field
supplies the last cardinality equality. The isomorphism we use is the
specific one induced by the corrected pairing.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
namespace MRScout.Perfect
open MRField MRScout.Tower MRScout.Reduction Function
open scoped Classical
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {D : AddMonoid.End M}
    {F : AddMonoid.End N} {c r : ℕ} {E : Type} [Field E] [CharZero E] [IsAlgClosed E]

theorem characterEquiv (A : Type) [AddCommGroup A] [Finite A]
    (L : Type) [Field L] [CharZero L] [IsAlgClosed L] :
    Nonempty ((A →+ Additive Lˣ) ≃ A) := by
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative A) L
  exact ⟨AddMonoidHom.toMultiplicativeLeft.trans (e.toEquiv.trans Multiplicative.toAdd)⟩

variable {P : Family D (Additive Eˣ)} (f : Cover P F c)

theorem bijective (r : ℕ) (hc : Finite (level D c)) (hr : Finite (level D r)) :
    Bijective (Descend.dual f r) := by
  obtain ⟨e⟩ := characterEquiv (level D r) E
  have : Finite (level D r →+ Additive Eˣ) := Finite.of_injective _ e.injective
  exact (Nat.bijective_iff_injective_and_card _).mpr
    ⟨Descend.injective f r, (Reduction.size f hc r).trans (Nat.card_congr e).symm⟩

def perfect (r : ℕ) (hc : Finite (level D c)) (hr : Finite (level D r)) :
    level F r ≃+ (level D r →+ Additive Eˣ) :=
  AddEquiv.ofBijective (Descend.dual f r) (bijective f r hc hr)

theorem detects (hc : Finite (level D c)) (hr : Finite (level D r))
    (x : level D r) (hx : ∀ y : level F r, Descend.value f r x.val y.val = 0) : x = 0 := by
  by_contra h
  have ne : Multiplicative.ofAdd x ≠ 1 := fun e => h (congrArg Multiplicative.toAdd e)
  obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    (Multiplicative (level D r)) E ne
  obtain ⟨y,hy⟩ := (bijective f r hc hr).2 χ.toAdditiveRight
  have he := DFunLike.congr_fun hy x
  exact hχ (congrArg Additive.toMul (he.symm.trans (hx y)))

end MRScout.Perfect
#print axioms MRScout.Perfect.perfect
#print axioms MRScout.Perfect.detects
