import MRField.CommonNear

/-!
# Conditioning the common pointed sample on prescribed readings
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


namespace Shield
open scoped BigOperators
variable (d : Shield s c t R U X i j) (hn : 1 < n) (hu : 0 < U) (hd : n ∣ N)
    (α : I → Kˣ) (y : GroupOf I n)

abbrev Copies (G : Type) [Group G] :=
  {u : Trials L G N R U i j // atSlot n α (d.take hn hu hd u) = y}

def unwrap (u : d.Copies hn hu hd α y G) :
    {w : Opening (kind s c) s.S U i j none // atSlot n α w = y} :=
  ⟨d.take hn hu hd u.val,u.prop⟩

theorem unwrap_mass [Fintype (Opening (kind s c) s.S U i j none)] :
    letI := incAlg h
    EqualMass (d.unwrap (G := G) hn hu hd α y) (mult K L G N n) := by
  let _ := incAlg h
  exact (d.uniform (G := G) hn hu hd).restrict (fun w => atSlot n α w = y)

variable {α y} {D : Type} [Group D] [Fintype D] (proj : G →* D)
    (φ : D →* GroupOf I n)
    (hp : φ.comp (proj.comp ρ) = groupMap s.primitive (inc h) α)
    (ha : ∀ u, Pole s.S (t u) (α u))

omit [Fintype G] [Fintype D] in
include hp ha in
theorem condition (u : Trials L G N R U i j) :
    atSlot n α (d.take hn hu hd u) = y ↔ φ (proj (traceOf ρ d.avoid u)) = y := by
  rw [d.reading (ρ := ρ) hn hu hd ha (φ.comp proj) hp]
  rfl

def readFibre (hp : φ.comp (proj.comp ρ) = groupMap s.primitive (inc h) α)
    (ha : ∀ u, Pole s.S (t u) (α u)) (u : d.Copies hn hu hd α y G) :
    {g : D // φ g = y} :=
  ⟨proj (traceOf ρ d.avoid u.val),(d.condition hn hu hd proj φ hp ha u.val).mp u.prop⟩

theorem signed (hp : φ.comp (proj.comp ρ) = groupMap s.primitive (inc h) α)
    (ha : ∀ u, Pole s.S (t u) (α u))
    [Nonempty (d.Copies hn hu hd α y G)] {δ : ℝ}
    (hl : Near (proj ∘ traceOf ρ d.avoid : Trials L G N R U i j → _) δ)
    (f : {g : D // φ g = y} → ℝ) (hf : ∀ g, |f g| ≤ 1) :
    |(𝔼 u, f (d.readFibre hn hu hd proj φ hp ha u)) - 𝔼 g, f g| ≤ 2*δ :=
  hl.signed (d.condition hn hu hd proj φ hp ha) (fun _ => rfl) f hf

end Shield
end Auxiliary
end MRField
#print axioms MRField.Auxiliary.Shield.unwrap_mass
#print axioms MRField.Auxiliary.Shield.signed
