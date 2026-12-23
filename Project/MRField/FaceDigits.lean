import MRField.FinitePair

/-! # Recording the two readings at the same group element to one extra digit -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1070000
namespace MRField.FinitePair
open MRChecks MRChecks.Power MRChecks.Scored Submodule
variable {k l p colors : ℕ} [Fact p.Prime] {L R M N G : Type}
    [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {π : R}

abbrev Digit (π : R) (l : ℕ) (M : Type) [AddCommGroup M] [Module R M] :=
  M ⧸ multiples π (l+1) M

abbrev Letters (π : R) (l : ℕ) (M N : Type) [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] := Set (Digit π l M × Digit π l N)

def encode (π : R) (l : ℕ) (x : G → M) (y : G → N) : Letters π l M N :=
  Set.range fun g => (Submodule.Quotient.mk (x g),Submodule.Quotient.mk (y g))

def decode (v : Letters π l M N) : Set (M × N) :=
  {z | (Submodule.Quotient.mk z.1,Submodule.Quotient.mk z.2) ∈ v}

theorem present (π : R) (l : ℕ) (x : G → M) (y : G → N) (g : G) :
    (x g,y g) ∈ decode (encode π l x y) := ⟨g,rfl⟩

theorem read_back {x : G → M} {y : G → N} {a : M} {b : N}
    (h : (a,b) ∈ decode (encode π l x y)) :
    ∃ g, x g - a ∈ multiples π (l+1) M ∧ y g - b ∈ multiples π (l+1) N := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g,(Submodule.Quotient.eq _).mp (congrArg Prod.fst hg),
    (Submodule.Quotient.eq _).mp (congrArg Prod.snd hg)⟩

def fromDigits (π : R) (l : ℕ)
    [Finite (M ⧸ multiples π l M)] [Finite (N ⧸ multiples π l N)]
    (read : Fin colors → Finset (Fin k) → L → Letters π l M N) :
    Data π l k colors L M N where
  first := cardinal π l M
  second := cardinal π l N
  pairs c H v := decode (read c H v)

theorem reduction_eq {X : Type} [AddCommGroup X] [Module (ZMod p) X]
    {P : Submodule R M} (f : Generators.Reduction (p := p) π P X)
    (floor : multiples π l M ≤ P) (a b : P)
    (same : a.val - b.val ∈ multiples π (l+1) M) : f.val a = f.val b := by
  obtain ⟨z,hz⟩ := same
  let w : P := ⟨π^l • z,floor ⟨z,rfl⟩⟩
  have e : a - b = π • w := Subtype.ext (by
    change a.val - b.val = π • π^l • z
    rw [hz,pow_succ' π l,mul_smul])
  apply sub_eq_zero.mp
  rw [← map_sub,e,f.linear,f.zero,zero_smul]

end MRField.FinitePair
#print axioms MRField.FinitePair.read_back
#print axioms MRField.FinitePair.reduction_eq
