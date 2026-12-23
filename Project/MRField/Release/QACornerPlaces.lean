import MRField.Release.QACornerDescent

/-!
# A single list of places for both upper cochains

Use the two prolongations of the sampled marks, and the standard
prolongation at every remaining finite place.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace QACorner
open MRField.Arch OAI.NumberTheory.Transcendence Arith Arith.Local
abbrev Point := Σ ℓ : Nat.Primes, qbar →+* Qpbar ℓ.val

variable {ℓ : ℕ} [h : Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
local notation "𝓚" => number K

def point (e : qbar →+* Qpbar ℓ) : Point := ⟨⟨ℓ,h.out⟩,e⟩
def standard (v : FinPlace 𝓚) : Point := ⟨v.resPrime,pointAt v⟩

namespace Point
variable (K)

def place (i : Point) := finPlace (number K) i.2
abbrev group (i : Point) := localGal (number K) i.2
abbrev map (i : Point) : group K i →* SAV.GK K := localMap (k := K) i.2

abbrev Conditions (R U : Type) [CommRing R] [AddCommGroup U] [Module R U] :=
  ∀ i : Point, Submodule R (group K i → U)

def places (a b : Point) : Set Point :=
  {i | i = a ∨ i = b ∨ ∃ v : FinPlace (number K),
    v ≠ place K a ∧ v ≠ place K b ∧ i = standard v}

variable {K}
@[simp] theorem standard_place (v : FinPlace 𝓚) : place K (standard v) = v :=
  finPlace_pointAt v

theorem cover (a b : Point) (v : FinPlace 𝓚) :
    ∃ i ∈ places K a b, place K i = v := by
  by_cases ha : v = place K a
  · exact ⟨a,.inl rfl,ha.symm⟩
  by_cases hb : v = place K b
  · exact ⟨b,.inr (.inl rfl),hb.symm⟩
  exact ⟨standard v,.inr (.inr ⟨v,ha,hb,rfl⟩),standard_place v⟩

end Point
end QACorner
#print axioms QACorner.Point.standard_place
#print axioms QACorner.Point.cover
