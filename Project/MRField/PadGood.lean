import MRField.PadGroups
import MRField.AmbientGood

/-!
# Transferring the ambient inertia criterion to scheme points

The auxiliary decomposition group is used algebraically. Its discrete
topology is convenient here. Galois cocycles on the original fields
continue to use their own topologies.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 860000
namespace MRField.Ambient
open SAV SAV.Descent OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits
open scoped Classical
variable {k K : Type} [Field k] [NumberField k] [Algebra k ℂ]
  [Field K] [NumberField K] [Algebra k K]
  (i : AlgebraicClosure K →ₐ[k] ℂ) {r : Nat.Primes} (e : Pad r)
variable (A : AbVar k) {p : ℕ}
  (ok : (action A i).InertiaGood r) (away : ¬ r.val ∣ p)

theorem defined {L : Type} [Field L] [Algebra k L]
    (j : AlgebraicClosure L →ₐ[k] ℂ) (hj : image j ≤ padAlg e) (x : A.Point (AlgebraicClosure L)) :
    (action A i).Defined (padAlg e) (A.map j x) := by
  intro g hg
  have h : (gEquiv (base i) g).toAlgHom.comp j = j :=
    AlgHom.ext fun y => hg _ (hj ⟨y,rfl⟩)
  change A.map (gEquiv (base i) g).toAlgHom (A.map j x) = _
  rw [← A.map_comp,h]

include ok away in
theorem transfer {L : Type} [Field L] [Algebra k L]
    (j : AlgebraicClosure L →ₐ[k] ℂ) (hj : image j ≤ padAlg e)
    (g : fixer (ground i)) (u : fixer (ground j)) (hu : u.val = g.val)
    (hg : g.val ∈ inertia e) (x : A.Point (AlgebraicClosure L)) (n : ℕ)
    (h : (p^n) • (A.act (cut j u) x - x) = 0) :
    A.act (cut j u) x = x := by
  have eq : A.map j (A.act (cut j u) x) = (action A i).act g (A.map j x) := by
    rw [map_act]
    have ef : (gEquiv (base j) u).toAlgHom = (gEquiv (base i) g).toAlgHom :=
      AlgHom.ext fun z => DFunLike.congr_fun hu z
    exact congrArg (fun v : ℂ →ₐ[k] ℂ => A.map v (A.map j x)) ef
  apply A.map_injective j
  rw [eq]
  exact ok (m := p^n) (fun d => away (r.property.dvd_of_dvd_pow d))
    (defined i e A j hj x) g hg (by rw [← eq,← map_sub,← map_nsmul,h,map_zero])

theorem global_image : image i ≤ alg := by
  rintro _ ⟨x,rfl⟩
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  exact mem_algebraicClosure_iff.mpr
    ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map i.toRingHom.toRatAlgHom).isAlgebraic

include ok away in
theorem global_good : Orbit.InertiaGood (pointAction A K) (atInertia i e) p := by
  rintro _ ⟨g,hg,rfl⟩ x n h
  exact transfer i e A ok away i ((global_image i).trans (alg_le_padAlg _))
    (overBase e _ g) (overBase e _ g) rfl hg _ n h

end MRField.Ambient
#print axioms MRField.Ambient.global_good
