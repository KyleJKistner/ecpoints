import Bridge.Archimedean
import OAI.NumberTheory.RankCircuits.XL.North.Prime
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
# Local tests at precisely the finite primes of ℚ

For odd torsion in the Weil–Châtelet group of an abelian variety
over ℚ, identify the all-places condition in SAV with vanishing over
the usual p-adic fields for any prescribed system of lifts.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
namespace ECPoints.Bridge
open SAV NumberField IsDedekindDomain OAI.NumberTheory.RankCircuits.XL

theorem finite_equiv (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nonempty ((Place.finite v).Completion ≃+* ℚ_[Rat.HeightOneSpectrum.primesEquiv v]) :=
  ⟨(Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv⟩

theorem place_equiv (q : Nat.Primes) :
    ∃ v : Place ℚ, Nonempty (ℚ_[q] ≃+* v.Completion) :=
  ⟨.finite (Rat.HeightOneSpectrum.primesEquiv.symm q),
    ⟨(Padic.adicCompletionEquiv (𝓞 ℚ) q).toRingEquiv⟩⟩

variable (A : AbVar ℚ) (s : ∀ q : Nat.Primes, Lift ℚ ℚ ℚ_[q])

theorem sha_finite_places {n : ℕ} (hn : Odd n) (x : A.H1 ℚ) (hx : n • x = 0) :
    x ∈ A.Sha ℚ ↔ ∀ q, A.res (s q) x = 0 := by
  rw [AbVar.mem_Sha_iff]
  constructor
  · intro h q
    obtain ⟨v,⟨e⟩⟩ := place_equiv q
    let _ : Algebra ℚ v.Completion := Place.instAlgebraCompletion v
    exact (zero_equiv A (s q) (v.lift ℚ) e.toRatAlgEquiv x).mpr (h v)
  · intro h v
    cases v with
    | infinite w =>
      obtain ⟨e⟩ := real_equiv w
      let _ : Algebra ℚ (Place.infinite w).Completion := Place.instAlgebraCompletion _
      exact real_place A ((Place.infinite w).lift ℚ) hn x hx e
    | finite w =>
      obtain ⟨e⟩ := finite_equiv w
      let _ : Algebra ℚ (Place.finite w).Completion := Place.instAlgebraCompletion _
      exact (zero_equiv A ((Place.finite w).lift ℚ)
        (s (Rat.HeightOneSpectrum.primesEquiv w)) e.toRatAlgEquiv x).mpr (h _)

end ECPoints.Bridge
#print axioms ECPoints.Bridge.sha_finite_places
