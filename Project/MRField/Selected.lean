import MRField.Comparable
import MRField.SupplyKey
import MRField.Pigeon

/-!
# Extraction of a single product with positive density
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : Type} [Field L] [NumberField L]
  {S : Finset (FinPlace (Arch.number k))} {n : ℕ} [NeZero n]
  {p m : ℕ} [hp : Fact p.Prime]

open Cells Euler
variable {A : Type} {a b X U ε : ℝ} {i J x : ℕ}
  {c : Atom (Arch.number k) n → A} {P : A → Prop}
  {f : Arch.number k →+* L}

def code (c : Atom (Arch.number k) n → A) (U : ℝ) (i : ℕ) (z : Trial k n) :=
  (z.1, Word.key (tag c U i) z.2)

def chamber (c : Atom (Arch.number k) n → A) (S : Finset (FinPlace (Arch.number k)))
    (U : ℝ) (i : ℕ) (ν : Hecke (Arch.number k)) (T : Finset (Key (Arch.number k) n A)) :=
  {z : Trial k n | z.1 = ν ∧ z.2 ∈ Cells.members c S U i T}

theorem sub_chamber {ν : Hecke (Arch.number k)} {T : Finset (Key (Arch.number k) n A)}
    (hu : 0 < U) (hc : ν ∈ allowed S n) (hr : Ready P U X a b i J T) :
    chamber c S U i ν T ⊆ fibre (samples S n (2*X)) (code c U i) (ν,T) := by
  rintro ⟨w,y⟩ ⟨hw,hy⟩
  change w = ν at hw
  subst w
  exact ⟨⟨hc,Finset.mem_coe.mpr (within c hu hr.cost hy)⟩,Prod.ext rfl hy.1⟩

def Covered (c : Atom (Arch.number k) n → A) (P : A → Prop)
    (S : Finset (FinPlace (Arch.number k))) (U X a b : ℝ) (i J : ℕ) (z : Trial k n) :=
  z.1 ∈ allowed S n ∧ Ready P U X a b i J (code c U i z).2 ∧
    z.2 ∈ Cells.members c S U i (code c U i z).2

theorem select (hu : 0 < U) (he : 0 ≤ ε) {E : Set (Trial k n)} (test : Trial k n → Prop)
    (hc : ∀ z ∈ E, Covered c P S U X a b i J z)
    (ht : ∀ z ∈ E, test z)
    (hd : ε * (samples S n (2*X)).ncard < (E.ncard : ℝ)) :
    ∃ ν ∈ allowed S n, ∃ T, Ready P U X a b i J T ∧
      ε * (chamber c S U i ν T).ncard <
        ({z ∈ chamber c S U i ν T | test z}.ncard : ℝ) := by
  have hs : E ⊆ samples S n (2*X) := by
    intro z hz
    obtain ⟨hc₁,hc₂,hc₃⟩ := hc z hz
    exact ⟨hc₁,Finset.mem_coe.mpr (within c hu hc₂.cost hc₃)⟩
  have hF := samples_finite S n (2*X)
  obtain ⟨z,hz,h⟩ := pigeon hF hs (code c U i) he hd
  obtain ⟨hc₁,hc₂,hc₃⟩ := hc z hz
  let T := (code c U i z).2
  refine ⟨z.1,hc₁,T,hc₂,?_⟩
  have hb : chamber c S U i z.1 T ⊆ fibre (samples S n (2*X)) (code c U i) (code c U i z) :=
    sub_chamber hu hc₁ hc₂
  have hf : (fibre (samples S n (2*X)) (code c U i) (code c U i z)).Finite := hF.sep _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Set.ncard_le_ncard hb hf)) he)
  refine h.trans_le (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ((hf.subset hb).sep test)))
  rintro w ⟨hw,e⟩
  have hmem := (hc w hw).2.2
  rw [e] at hmem
  have h₁ := congrArg Prod.fst e
  exact ⟨⟨h₁,hmem⟩,ht w hw⟩

end Sampling
end MRField
#print axioms MRField.Sampling.select
