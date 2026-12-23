import MRField.Release.QAInterpWorkingList

/-! Lossless finite encoding of each digit in the original trace palette.
Only an injection of finite sets is used. In particular the inclusion of
a proper sublattice need not be injective after reduction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 8200
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit SAV MRChecks.Power
open scoped Classical

namespace LatticeDigits
variable {R U M : Type} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup M] {π : R} {D : AddMonoid.End M} (q : QACorner.Readings π U D)

def digitEquiv (n : ℕ) : Dig π n U ≃ level D n :=
  Equiv.ofBijective (fun x => q.cut n (representative x)) (by
    constructor
    · intro x y he
      have sub := (q.congr n (representative x) (representative y)).mp
        (congrArg Subtype.val he)
      exact (represented x).symm.trans (((Submodule.Quotient.eq _).mpr sub).trans (represented y))
    intro y
    obtain ⟨x,rfl⟩ := q.surjective n y
    refine ⟨Submodule.Quotient.mk x,Subtype.ext ((q.congr n _ _).mpr ?_)⟩
    exact (Submodule.Quotient.eq _).mp (represented _))

end LatticeDigits

namespace Working
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t : ℕ}
    [hp : Fact p.Prime] {P : QADuality.Piece A p t} (L : Working P)
local notation "π" => Coeff.pi p t

theorem digit_card (n : ℕ) :
    Nat.card (Dig π n ↥L.space) = Nat.card (Dig π n ↥P.lattice) := by
  have hf := P.finite L.loss
  have h : Finite (level P.proj.operator L.loss) :=
    Finite.of_surjective _ (P.digitEquiv L.loss).surjective
  exact (Nat.card_congr (LatticeDigits.digitEquiv L.digits n)).trans
    ((L.index.size P.surjective h n).trans (Nat.card_congr (P.digitEquiv n).toEquiv).symm)

theorem finite (n : ℕ) : Finite (Dig π n ↥L.space) := by
  have := P.finite n
  exact Nat.finite_of_card_ne_zero (by rw [L.digit_card]; exact Nat.card_pos.ne')

def recode (n : ℕ) : Dig π n ↥L.space ≃ Dig π n ↥P.lattice := by
  have := P.finite n
  have := L.finite n
  letI := Fintype.ofFinite (Dig π n ↥P.lattice)
  letI := Fintype.ofFinite (Dig π n ↥L.space)
  exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using L.digit_card n)

def encode (n : ℕ) : Dig π n ↥L.space ↪ Dig π n (Trace A p t) :=
  (L.recode n).toEmbedding.trans ⟨P.digitMap n,P.digit_injective n⟩

theorem digit_bound (n : ℕ) :
    Nat.card (Dig π n ↥L.space) ≤ Nat.card (MRField.killed p (Geom A)) ^ n := by
  have := finite_one A p t
  have := finite_digits π (T := Trace A p t) n
  exact (Nat.card_le_card_of_injective _ (L.encode n).injective).trans (digits_bound A p t n)

end Working
end QAInterp
#print axioms QAInterp.LatticeDigits.digitEquiv
#print axioms QAInterp.Working.digit_card
#print axioms QAInterp.Working.finite
#print axioms QAInterp.Working.encode
#print axioms QAInterp.Working.digit_bound
