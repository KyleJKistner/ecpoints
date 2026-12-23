import MRField.PadExtension
import MRField.PadGroups

/-!
# Aligning the local lift with the chosen global embedding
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

structure Alignment where
  v : SAV.Place K
  adjust : Lift k K K
  j : AlgebraicClosure v.Completion →ₐ[k] ℂ
  compat : j.comp ((v.lift k).comp adjust).top = i
  base_le : ground j ≤ ground i ⊔ padQ e
  closure_le : image j ≤ padAlg e

theorem alignment : Nonempty (Alignment i e) := by
  obtain ⟨v,c,hc,hb⟩ := completion (base i) e
  have h : image c ≤ padAlg e := hb.trans
    (sup_le ((le_alg _).trans (alg_le_padAlg _)) (padQ_le _))
  obtain ⟨j,hj,hj'⟩ := extend_local e c h
  obtain ⟨f,hf,he⟩ := compatible i j (v.lift k).base (by rw [hj,hc])
  obtain ⟨σ,hσ⟩ := (v.lift k).exists_conjugate f hf.symm
  let a : Lift k K K := ⟨AlgHom.id k K,galHom k σ,σ.commutes⟩
  have eq : ((v.lift k).comp a).top = f.top := AlgHom.ext hσ
  exact ⟨⟨v,a,j,by rw [eq,he],by rw [ground,hj]; exact hb,hj'⟩⟩

namespace Alignment
variable {i e} (B : Alignment i e)

abbrev lift := (B.v.lift k).comp B.adjust

def attach : decomposition (ground i) e →* fixer (ground B.j) :=
  Subgroup.inclusion (fun _ h => Fixes.mono h B.base_le)

def here : decomposition (ground i) e →* GK B.v.Completion := (cut B.j).comp B.attach

theorem restrict (g : decomposition (ground i) e) :
    B.lift.res (B.here g) = restriction i e g :=
  cut_compatible i B.j B.lift B.compat (overBase e _ g) (B.attach g).prop

end Alignment
end MRField.Ambient
#print axioms MRField.Ambient.alignment
#print axioms MRField.Ambient.Alignment.restrict
