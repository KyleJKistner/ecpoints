import MRField.RotateRead
import MRField.FixedSupply

/-!
# Frobenius-marking correspondence for a single degree-one place
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Symbols
open Local Prime.PIT Place
open CFT.Kummer
variable {L : IntermediateField ℚ ℂ} [NumberField L] {p n : ℕ}
  [Fact p.Prime] [NeZero n] {ζ : L} {ι : qbar →+* Qpbar p} {σ : GK L}

open Ray
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
  {w : FinPlace L} {i : K →+* L}


variable {m : ℕ} {r : Nat.Primes}

theorem local_size (hζ : IsPrimitiveRoot ζ n) (hn : ¬ r.val ∣ n)
    (w : ↥(ones L r)) (hw : w.val.comap i = v) : choices n v.place = n := by
  have hf := (Finset.mem_filter.mp w.prop).2
  have hr := mem_pPlaces.mp (Finset.mem_filter.mp w.prop).1
  subst v
  apply Tame.enough _ (NeZero.ne _)
  · rwa [FinPlace.resPrime_comap,hr]
  rw [Primes.one_norm i hf]
  exact Primes.reduce hζ _ (by rwa [hr])

theorem marking (hζ : IsPrimitiveRoot ζ n) (hn : ¬ r.val ∣ n)
    (h : 1 < n) (hm : m ≠ 0) (hd : n ∣ m) (hu : Frobenius.Clear L r)
    (w : ↥(ones L r)) (hw : w.val.comap i = v) :
    ∃ e : (ZMod n)ˣ ≃ Exact v m n,
      ∀ (b : (ZMod n)ˣ) (a : Kˣ), isUnitAt v a →
        Ray.symbol (e b).val a = evaluate hζ i (Frobenius.globalFrob hu w) a ^ b.val.val := by
  have hi := Frobenius.chosen w
  have hw' : (finPlace L (Frobenius.choose w)).place.comap i = v.place := by
    rw [hi,← hw]
    rfl
  have h₁ : (finPlace L (Frobenius.choose w)).deg = 1 := by
    rw [FinPlace.deg,(inertia_le_localGal_iff ..).mp (hu (Frobenius.choose w)),one_mul,hi]
    exact (Finset.mem_filter.mp w.prop).2
  obtain ⟨χ,hχ,he⟩ := generator hζ hn (geo hu w) h₁ hw'
  have hc := (all_powers (NeZero.ne n) χ hχ).1.trans (local_size hζ hn w hw)
  refine ⟨Ray.enumerate h hm hd hc hχ,fun b a ha => ?_⟩
  rw [symbol_of_unit _ ha,← he _ ha]
  exact Char.pow_apply _ _ _

end Symbols
end MRField
#print axioms MRField.Symbols.marking
