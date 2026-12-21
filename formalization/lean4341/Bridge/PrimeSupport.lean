import Bridge.PrimeSites
import Bridge.SupportEq

/-!
# Arithmetic support for a chosen family of rational embeddings

Changing the chosen embedding does not alter the closed normal
subgroup tested by a local inertia condition.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7800

namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open scoped Topology
attribute [local instance] factInterp

variable (e : Embeddings) {s t : Set Nat.Primes} {p : Nat.Primes} (i : s ⊆ t)

abbrev old : s ↪ t := ⟨Set.inclusion i,Set.inclusion_injective i⟩

def Marks.extend (M : Marks s) (i : s ⊆ t) : Marks t :=
  ⟨old i M.q₀,old i M.q₁,fun h => M.distinct ((old i).injective h)⟩

theorem outside (v : t) (h : v ∉ Set.range (old i)) : v.val ∉ s :=
  fun hv => h ⟨⟨v.val,hv⟩,Subtype.ext rfl⟩

abbrev project := projection (includePlaces i)

theorem project_loc (q : Nat.Primes) :
    (project i).comp (loc e t q) = loc e s q := rfl

theorem project_char (hp : p ∈ s) :
    (character hp).comp (project i) = character (i hp) :=
  projection_tate (includePlaces i) (Detection.away hp) (Detection.away (i hp))

theorem kill (v : t) (hv : v ∉ Set.range (old i)) (g : GQp v.val) (hg : g ∈ North.inertia v.val) :
    project i (loc e t v.val g) = 1 := by
  rw [Curve.local_inertia_eq] at hg
  exact Detection.pi_inertia (e v.val) (fun h => outside i v hv
    ((Detection.support_finPlace Bottom _).mp h)) hg

theorem generate (N : Subgroup (GKS (supQ t))) [N.Normal]
    (hc : IsClosed (N : Set (GKS (supQ t))))
    (hi : ∀ v : t, v ∉ Set.range (old i) → ∀ g ∈ North.inertia v.val, loc e t v.val g ∈ N) :
    (project i).ker ≤ N := by
  let r := QuotientGroup.mk' (ramKernel (supQ t))
  let L := N.comap r
  have closed : IsClosed (L : Set (GK Bottom)) := hc.preimage QuotientGroup.continuous_mk
  have sub : ramKernel (supQ s) ≤ L := by
    apply ramKernel_le_normal _ closed
    intro v hv
    by_cases ht : v.resPrime ∈ t
    · let w : t := ⟨v.resPrime,ht⟩
      have new : w ∉ Set.range (old i) := by
        rintro ⟨a,h⟩
        have he : a.val = v.resPrime := congrArg Subtype.val h
        exact hv (show v.resPrime ∈ s from he ▸ a.property)
      have bound : inertiaGroup (finPlace Bottom (e v.resPrime)) ≤ L := by
        apply (inertiaGroup_le_normal (e v.resPrime) L).mpr
        rintro _ ⟨g,hg,rfl⟩
        exact hi w new g.val (by rw [Curve.local_inertia_eq]; exact hg)
      rwa [Detection.site_prime e] at bound
    intro g hg
    change r g ∈ N
    rw [show r g = 1 from (QuotientGroup.eq_one_iff _).mpr
      (inertiaGroup_le_ramKernel (supQ t) ht hg)]
    exact N.one_mem
  intro g hg
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (ramKernel (supQ t)) g
  exact sub ((QuotientGroup.eq_one_iff _).mp hg)

def support (M : Marks s) : Support (sites e (M.extend i)) (project i) s where
  old := old i
  q₀ := M.q₀
  q₁ := M.q₁
  distinct := M.distinct
  quotient := projection_quotient (includePlaces i)
  closed := isClosed_singleton.preimage (projection_quotient (includePlaces i)).continuous
  kill := kill e i
  generate N _ := generate e i N

theorem retained (M : Marks s) :
    Support.topSites (support e i M) = ⟨sites e M,fun _ => inferInstance⟩ := rfl

theorem away (hp : p ∈ s) (v : t) (hv : v ∉ Set.range (old i)) :
    (Curve.atPrime p v.val).deg = 0 := by
  rw [degree_at,ite_eq_right]
  exact fun h => outside i v hv (h ▸ hp)

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.support
