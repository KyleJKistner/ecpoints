import MRField.Release.Bridge.ProcyclicExtension
import OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob

/-!
# One local embedding for each finite place suffices

A primitive of a localized two-cocycle is equivalent to a lift to the
crossed extension. Conjugating the lift transports it between local
embeddings, including for ramified actions and noncentral extensions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Function Selmer Selmer.Bar Selmer.Primitive
open scoped Topology

variable {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]

section Lifts
variable {G H D : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group D] [TopologicalSpace D] {L : G →* Module.End k V} {z : G → G → V}

/-- Solvability of the localized cochain equation. -/
def SplitAt (L : G →* Module.End k V) (z : G → G → V) (r : H →* G) : Prop :=
  ∃ b : H → V, LC₁ (𝓝) b ∧ d1 (L.comp r) b = fun g h => z (r g) (r h)

namespace Cycle
open Crossed

theorem split_iff_lift [TopologicalSpace V] [DiscreteTopology V] (C : Cycle L z)
    (r : H →* G) (hr : Continuous r) :
    SplitAt L z r ↔ ∃ s : H →* Crossed C, Continuous s ∧ ∀ h, proj C (s h) = r h := by
  constructor
  · rintro ⟨b,hb,db⟩
    let t (h : H) := Crossed.mk C (-b h) (r h)
    have ht (g h : H) : t (g*h) = t g * t h := by
      have e : L (r g) (b h) - b (g*h) + b g = z (r g) (r h) :=
        congrFun (congrFun db g) h
      dsimp only [t]
      rw [mk_mul,map_mul,map_neg,← e]
      congr 1
      abel
    have hc := ((IsLocallyConstant.iff_eventually_eq _).mpr hb).continuous
    exact ⟨MonoidHom.mk' t ht,continuous_mk C hc.neg hr,fun _ => rfl⟩
  · rintro ⟨s,hs,he⟩
    have lc := (IsLocallyConstant.iff_continuous _).mpr ((continuous_fst C).comp hs).neg
    refine ⟨fun h => -fst C (s h), (IsLocallyConstant.iff_eventually_eq _).mp lc, ?_⟩
    funext g h
    simp only [d1,MonoidHom.comp_apply,map_mul,fst_mul_proj,he,map_neg]
    abel

theorem conjugate_split [IsTopologicalGroup G] (C : Cycle L z)
    {r : H →* G} (hr : Continuous r) {r' : D →* G} (hr' : Continuous r')
    (u : D →* H) (hu : Continuous u) (σ : G)
    (conj : ∀ d, r (u d) = MulAut.conj σ (r' d)) (split : SplitAt L z r) :
    SplitAt L z r' := by
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  obtain ⟨s,hs,he⟩ := (C.split_iff_lift r hr).mp split
  obtain ⟨x,hx⟩ := surjective_proj C σ
  apply (C.split_iff_lift r' hr').mpr
  refine ⟨(MulAut.conj x⁻¹).toMonoidHom.comp (s.comp u),
    (continuous_const.mul (hs.comp hu)).mul continuous_const,?_⟩
  intro d
  change proj C (x⁻¹ * s (u d) * x⁻¹⁻¹) = r' d
  rw [inv_inv,map_mul,map_mul,map_inv,he,hx,conj,MulAut.conj_apply]
  group

end Cycle
end Lifts


section Places

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p q : ℕ}
  [Fact p.Prime] [Fact q.Prime] {ι : qbar →+* Qpbar p} {κ : qbar →+* Qpbar q}

/-- One continuous comparison of the two local Galois groups, covering
conjugation by a global element. The two prime parameters may differ
definitionally, as happens for the point chosen over a place. -/
theorem embedding_comparison (h : finPlace K ι = finPlace K κ) :
    ∃ (σ : GK K) (u : localGal K ι →* localGal K κ), Continuous u ∧
      ∀ g, resK K κ (u g) = MulAut.conj σ (resK K ι g) := by
  obtain ⟨σ,hσ⟩ := exists_conjFrob h
  have aux (g : localGal K ι) : ∃ t : localGal K κ,
      resK K κ t = MulAut.conj σ (resK K ι g) :=
    (hσ.decomp _).mp ⟨g,rfl⟩
  choose u hu using aux
  have hmul (g h : localGal K ι) : u (g*h) = u g * u h := by
    apply resK_injective K κ
    rw [hu,map_mul,map_mul,map_mul,hu,hu]
  refine ⟨σ,MonoidHom.mk' u hmul,?_,hu⟩
  change Continuous u
  rw [(isClosedEmbedding_resK K κ).isInducing.continuous_iff]
  have e : resK K κ ∘ u = (MulAut.conj σ) ∘ resK K ι := funext hu
  rw [e]
  exact (continuous_const.mul (continuous_resK K ι)).mul continuous_const

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : G →* Module.End k V} {z : G → G → V}

theorem Cycle.same_place (C : Cycle L z) (r : GK K →* G) (hr : Continuous r)
    (h : finPlace K ι = finPlace K κ) (split : SplitAt L z (r.comp (resK K κ))) :
    SplitAt L z (r.comp (resK K ι)) := by
  obtain ⟨σ,u,hu,e⟩ := embedding_comparison h
  exact C.conjugate_split (r := r.comp (resK K κ)) (hr.comp (continuous_resK K κ))
    (hr.comp (continuous_resK K ι)) u hu (r σ) (fun g => by
      simp only [MonoidHom.comp_apply,e,MulAut.conj_apply,map_mul,map_inv]) split

theorem Cycle.from_pointAt (C : Cycle L z) (r : GK K →* G) (hr : Continuous r)
    (ι : qbar →+* Qpbar p)
    (split : SplitAt L z (r.comp (resK K (pointAt (finPlace K ι))))) :
    SplitAt L z (r.comp (resK K ι)) :=
  C.same_place r hr (finPlace_pointAt _).symm split

end Places
end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.Cycle.split_iff_lift
#print axioms ECPoints.Global.Procyclic.embedding_comparison
#print axioms ECPoints.Global.Procyclic.Cycle.same_place
#print axioms ECPoints.Global.Procyclic.Cycle.from_pointAt
