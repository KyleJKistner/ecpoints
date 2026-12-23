import OAI.NumberTheory.ShaAV.Descent.Bridge
import MRField.Discrete
import OAI.NumberTheory.ShaFiniteness.Pad.API

/-!
# Decomposition and inertia at an ambient place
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

abbrev decomposition (F : Amb) (e : Pad r) := fixer (F ⊔ padQ e)
abbrev inertiaGroup (F : Amb) (e : Pad r) := (inertia e).subgroupOf (decomposition F e)

theorem inertia_conj {g t : AutC} (hg : Fixes g (padQ e)) (ht : t ∈ inertia e) :
    g * t * g⁻¹ ∈ inertia e := by
  have hu : Fixes t (ur e) := ht
  apply fixes_sup.mpr
  refine ⟨(hg.mul (fixes_padQ_of_inertia ht)).mul hg.inv,fixes_adjoin.mpr ?_⟩
  rintro x ⟨m,hm,hx⟩
  have h : t (g⁻¹ x) = g⁻¹ x := by
    apply (fixes_adjoin.mp (fixes_sup.mp hu).2)
    exact ⟨m,hm,by rw [← map_pow,hx,map_one]⟩
  change g (t (g⁻¹ x)) = x
  rw [h]
  exact g.apply_symm_apply x

instance inertia_normal (F : Amb) : (inertiaGroup F e).Normal where
  conj_mem t ht g := inertia_conj e (fixes_sup.mp g.prop).2 ht

def overBase (F : Amb) : decomposition F e →* fixer F :=
  Subgroup.inclusion (fun _ h => (fixes_sup.mp h).1)

def restriction : decomposition (ground i) e →* GK K :=
  (cut i).comp (overBase e _)

def atPlace : Subgroup (GK K) := (restriction i e).range
def atInertia : Subgroup (GK K) := (inertiaGroup (ground i) e).map (restriction i e)

theorem inertia_le : atInertia i e ≤ atPlace i e := by
  rintro _ ⟨g,_,rfl⟩
  exact ⟨g,rfl⟩

end MRField.Ambient
#print axioms MRField.Ambient.inertia_normal
