import Bridge.RankTest
import OAI.NumberTheory.ShaAV

/-!
# An unconditional comparison on the OpenAI abelian variety

The heavy dependencies in this file supply finite generation and Sha
finiteness over every number field. The threshold is uniform in the
comparison field on the left of the test, whose base is fixed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ECPoints.Count
open SAV SAV.AbVar Profile Filter

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  (K L : Type) [Field K] [Algebra k K] [NumberField K]
  [Field L] [Algebra k L] [NumberField L]
  (p : ℕ) [hp : Fact p.Prime] (m : ℕ)

attribute [local instance] SAV.mordellWeil SAV.afterBaseChange

theorem finite_level_growth (i : ℕ) :
    step A K p i = p^rk A K * width (tors A K) p i * width (A.Sha K) p i := by
  have := MW.fg A K
  have := ShaFinite.finite A K
  exact step_formula A K p i

theorem rank_test (i : ℕ) (hi : cap A K < p^(i+1)) :
    rk A K + m ≤ rk A L ↔ ∀ j, p^m * step A K p i ≤ step A L p j := by
  have := MW.fg A K
  have := MW.fg A L
  have := ShaFinite.finite A K
  have := ShaFinite.finite A L
  exact all_levels A K L p m i hi

theorem rank_eventual :
    ∀ᶠ i in atTop, (rk A K + m ≤ rk A L ↔ p^m * step A K p i ≤ step A L p i) := by
  have := MW.fg A K
  have := MW.fg A L
  have := ShaFinite.finite A K
  have := ShaFinite.finite A L
  exact eventual A K L p m

end ECPoints.Count
#print axioms ECPoints.Count.finite_level_growth
#print axioms ECPoints.Count.rank_test
#print axioms ECPoints.Count.rank_eventual
