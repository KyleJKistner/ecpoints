import MRField.Shield

/-!
# Lifting a split option to a pointed trial

The auxiliary exponent and group do not affect the distribution of
the underlying prime with its actual local character.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical


namespace Auxiliary
open Local Place Finset IntermediateField Frobenius
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n : ℕ} [NeZero n] {F : Finset Kˣ} {r : Nat.Primes}

variable {ζ : L} {S : Finset (FinPlace K)} {u : Set Nat.Primes}
open Ray

open Primes Prime.PIT
variable {h : K ≤ L} {v : FinPlace K}

open Primes.Cells Sites Euler Ray Symbols
variable {A : Type} (s : Setup h n) {c : Atom K n → A}
  {U X a b : ℝ} {i j J : ℕ} {I : Type} [Fintype I]
  {t : I → FinPlace K} {α : I → Kˣ}

variable {s} {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {R : Finset Nat.Primes} {C : ℝ} {ρ : GK L →* G}


theorem Shield.avoid (d : Shield s c t R U X i j) : Avoid L R :=
  fun r hr => (d.safe r hr).clear

def Shield.take (d : Shield s c t R U X i j)
    (hn : 1 < n) (hu : 0 < U) (hd : n ∣ N) (u : Trials L G N R U i j) :
    Opening (kind s c) s.S U i j none :=
  letI := incAlg h
  haveI := s.gal
  haveI := galoisRel h
  slotOf s.primitive hn (dvd_refl n) hd d.safe hu (kind_iff s)
    (fun v hv => d.contains (Sites.reserve (t := t) v hv))
    (fun a ha hg => d.untouched ⟨a,ha,hg⟩) u

theorem Shield.uniform [Fintype (Opening (kind s c) s.S U i j none)]
    (d : Shield s c t R U X i j) (hn : 1 < n) (hu : 0 < U) (hd : n ∣ N) :
    letI := incAlg h
    EqualMass (d.take (G := G) hn hu hd) (mult K L G N n) := by
  let _ := incAlg h
  have := s.gal
  have := galoisRel h
  exact mass_slot s.primitive hn (dvd_refl n) hd d.safe hu (kind_iff s)
    (fun v hv => d.contains (Sites.reserve (t := t) v hv))
    (fun a ha hg => d.untouched ⟨a,ha,hg⟩)

omit [Fintype G] in
theorem Shield.reading (d : Shield s c t R U X i j)
    (hn : 1 < n) (hu : 0 < U) (hd : n ∣ N) (ha : ∀ j, Pole s.S (t j) (α j))
    (proj : G →* GroupOf I n) (hp : proj.comp ρ = groupMap s.primitive (inc h) α)
    (u : Trials L G N R U i j) :
    atSlot n α (d.take hn hu hd u) = proj (traceOf ρ d.avoid u) := by
  let _ := incAlg h
  have := s.gal
  have := galoisRel h
  exact joint_reading s.primitive hn (dvd_refl n) hd d.safe hu (kind_iff s)
    (fun v hv => d.contains (Sites.reserve (t := t) v hv))
    (fun a ha hg => d.untouched ⟨a,ha,hg⟩) ha d.avoid proj hp u

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.Shield.uniform
#print axioms MRField.Auxiliary.Shield.reading
