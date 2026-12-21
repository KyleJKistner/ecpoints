import Bridge.PrimeExcisionInflate
import Selmer.OldContinuousDescent

/-!
# Old Selmer descent on the arithmetic support

The smaller diagram can use the literal retained positive terms from
the larger one. This avoids comparing two arbitrary choices of local
generators. More generally, containment at the retained terms suffices
for descent of all global representatives.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

attribute [local instance] Site.grp Site.top Site.cont Site.sep
open Selmer.ContinuousFibre
open ECPoints.Curve ECPoints.Global.NorthBridge Selmer.ResidualRows
open Selmer.Frobenius DualNumber TrivSqZeroExt
open scoped Selmer.Pairing ECPoints.Tate





variable (e : Embeddings) {s t : Set Nat.Primes} (M : Marks s) (L : Marks t)
  (i : s ⊆ t)

theorem project_open : IsOpenMap (project i) :=
  IsOpenMap.of_comp (QuotientGroup.isQuotientMap_mk (ramKernel (supQ t))).continuous
    (QuotientGroup.isQuotientMap_mk (ramKernel (supQ t))).surjective
    (QuotientGroup.isOpenMap_coe (N := ramKernel (supQ s)))

section Restriction

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {μ : GKS (supQ s) →* Module.End R V}
  {ν : GKS (supQ t) →* Module.End R V}
  (G : Diagram (sites e L) ν (𝓝) (fun _ => 𝓝))
  (eq : ν = μ.comp (project i))

theorem down_lc (hc : LC₁ (𝓝) ν) (eq : ν = μ.comp (project i)) : LC₁ (𝓝) μ := by
  subst ν
  intro g
  obtain ⟨h,rfl⟩ := (projection_quotient (includePlaces i)).surjective g
  refine Filter.mem_of_superset ((project_open i).image_mem_nhds (hc h)) ?_
  rintro _ ⟨z,hz,rfl⟩
  exact hz

section AtOld
variable {Δ Γ Λ : Type*} [Group Δ] [Group Γ] [Group Λ]
  {α : Γ →* Module.End R V} {N : Δ → Filter Δ}
  {l : Δ →* Γ} {r : Δ →* Λ} {π : Λ →* Γ} (h : π.comp r = l)

def unpull (h : π.comp r = l) (P : Positive ((α.comp π).comp r) N) :
    Positive (α.comp l) N :=
  ((MonoidHom.comp_assoc r π α).trans (congrArg α.comp h)) ▸ P

theorem pull_unpull (P : Positive ((α.comp π).comp r) N) : pull h (unpull h P) = P := by
  subst l
  rfl

end AtOld

def restrictPos (v : s) : Positive (μ.comp ((sites e M).loc v)) (𝓝) :=
  unpull (project_loc e i v.val) (eq ▸ G.pos (old i v) :
    Positive ((μ.comp (project i)).comp ((sites e L).loc (old i v))) (𝓝))

def restrict : Diagram (sites e M) μ (𝓝) (fun _ => 𝓝) where
  mul := mul_nhds
  local_mul _ := mul_nhds
  loc := site_cont e M
  act := down_lc i G.act eq
  pos := restrictPos e M L i G eq

theorem restrict_pull (H : Diagram (sites e L) (μ.comp (project i)) (𝓝) (fun _ => 𝓝))
    (v : s) : H.pos (old i v) =
      pull (project_loc e i v.val) ((restrict e M L i H (μ := μ) rfl).pos v) :=
  (pull_unpull _ _).symm

theorem restrict_first (v : s) :
    ((restrict e M L i G eq).pos v).u1 = (G.pos (old i v)).u1 := by
  subst ν
  exact (pull_u1 (project_loc e i v.val) _).symm.trans
    (congrArg Positive.u1 (restrict_pull e M L i G v).symm)

theorem restrict_second (v : s) :
    ((restrict e M L i G eq).pos v).u2 = (G.pos (old i v)).u2 := by
  subst ν
  exact (pull_u2 (project_loc e i v.val) _).symm.trans
    (congrArg Positive.u2 (restrict_pull e M L i G v).symm)

end Restriction

section Descent

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {μ : GKS (supQ s) →* Module.End k V}
  {ν : GKS (supQ t) →* Module.End k V}
  (J : Diagram (sites e M) μ (𝓝) (fun _ => 𝓝))
  (G : Diagram (sites e L) ν (𝓝) (fun _ => 𝓝))
  (eq : ν = μ.comp (project i))
  (silent : ∀ v : t, v.val ∉ s → (G.pos v).u1 = ⊥)

def descent (reflect : ∀ v : s, (G.pos (old i v)).u1 ≤ (J.pos v).u1) :
    OldContinuous.Descent J G (project i) where
  onto := (projection_quotient (includePlaces i)).surjective
  opened _ _ := (project_open i).image_mem_nhds
  compatible := DFunLike.congr_fun eq
  added := (Set.range (old i))ᶜ
  lost v hv := kill e i v hv
  silent v hv := silent v (outside i v hv)
  generated N _ hN := generate e i N (N.isClosed_of_isOpen (N.isOpen_of_mem_nhds hN))
  site := old i
  localMap _ := MonoidHom.id _
  square _ _ := rfl
  reflect v _ h := reflect v h

def restrict_descent :
    OldContinuous.Descent (restrict e M L i G eq) G (project i) :=
  descent e M L i _ G eq silent (fun v => (restrict_first e M L i G eq v).ge)

end Descent
end ECPoints.Global.Prime.Excision

#print axioms ECPoints.Global.Prime.Excision.descent
#print axioms ECPoints.Global.Prime.Excision.restrict_descent
