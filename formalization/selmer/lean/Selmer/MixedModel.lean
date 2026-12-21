import Selmer.MixedModelData

/-!
# A single paired minimal model over a finite local coefficient ring

Only the map to the residue field is used. Starting with a global
Selmer basis over that field, lift its representatives to integral
cochains, compute the two residual ranks by ordinary duality and
construct the paired contraction over the source ring. Its degree-one
inclusion represents exactly the chosen basis. The same contraction
underlies all the specializations in Presentation.IsPresentation.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.MixedModel
open ContinuousFibre Primitive ResidualRows Boundary Bar Subcomplex
  ResidualSplitting Reduction

variable {E k : Type*} [CommRing E] [Field k]

variable {V W Γ S ι : Type*} [StarRing E] [StarRing k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group Γ]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End E V} {L₀ : Γ →* Module.End k W}
  {F : Diagram A L N O} {G : Diagram A L₀ N O}
  {f : Translation.Form E V} {f₀ : Translation.Form k W}
  {χ : Γ →* E} {χ₀ : Γ →* k} {p : V →+ W}
  [Finite E]

namespace Data

variable {red : Chart.Transition p f χ f₀ χ₀ L L₀}
  {charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ χ₀ F G}
  (D : Data red charts)

variable [Fintype ι] [DecidableEq ι]
variable [TrivialStar k] [Fintype S] [Module.Free E V] [Module.Finite E V]

set_option maxHeartbeats 3500000 in
/-- The representatives may alternatively be prescribed over the
coefficient ring. Only their reductions must be cycles whose global
components represent the specified basis. -/
theorem presentation_of_columns (h : (ι → E) →ₗ[E] F.X)
    (closed : ∀ a, G.differential₁ (columns F G (fun v => (charts v).low) h a) = 0)
    (basis : GlobalColumns G (fun i => p ∘ (h (Pi.single i 1)).val.1)) :
    letI := RingHom.ker_isMaximal_of_surjective red.ρ red.surj
    ∃ M : Matrix ι ι E, ∃ T : Tail.Model F.differential₀ F.differential₁
      charts.tail.g charts.tail.d (charts.tail.g ∘ₗ sectionMap (RingHom.ker red.ρ) charts.tail.g)
      (action M), Presentation.IsPresentation (RingHom.ker red.ρ) D.half h D.cups T := by
  let m := RingHom.ker red.ρ
  letI := RingHom.ker_isMaximal_of_surjective red.ρ red.surj
  letI : Finite (E ⧸ m) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := m))
  letI : Finite k := Finite.of_surjective _ red.surj
  letI := D.finite
  letI := finite_of_places A L₀ O
  letI : ∀ v, Module.Free E (charts.tail.U v) := charts.free
  letI : ∀ v, Module.Finite E (charts.tail.U v) := charts.finite
  obtain ⟨n,nil⟩ := D.nil
  let low := fun v => (charts v).low
  let positives := fun v => (charts v).positive
  let good := fun v => (charts v).good₀
  let pos := fun v => (charts v).terms
  let vanish := fun v => (charts v).erase
  letI := projective_X red.ρ red.surj nil F pos
  letI := projective_Y red.ρ red.surj nil F pos
  letI := projective_tail red.ρ red.surj nil F charts.tail
  have cycle (x : ι → E) : F.differential₁ (h x) ∈ m • (⊤ : Submodule E F.Y) := by
    apply (reduce_cycle F G low nil pos D.ker red.act _).mp
    have e : (⟨_,reduce_one F G low (h x)⟩ : G.X) =
        columns F G low h (red.ρ ∘ x) := Subtype.ext (columns_apply F G low h red.smul x).symm
    rw [e]
    exact closed _
  have gb : GlobalColumns G (fun i => (columns F G low h (Pi.single i 1)).val.1) := by
    simp only [column_apply]
    exact basis
  obtain ⟨test,ind⟩ := basis_of_columns G (fun v => (charts v).compare)
    (columns F G low h) closed gb
  have one := classes F G low h red.smul nil pos D.ker red.act red.onto red.surj
    rfl cycle test
  have h₀ := no_invariants F nil pos D.ker red.act D.fixed
  have tateDual := localDuality_of_nondegenerate G.action D.kill₀ D.sim₀ D.tateDual
  have lag := diagram_maximal D.kill₀ D.sim₀ tateDual G good vanish
    (half_of_dimension G (dimension_of_places G D.dims))
  obtain ⟨e⟩ := diagram_rank G good D.kill₀ D.sim₀ vanish tateDual lag D.compact D.globalDual
    F nil pos D.ker red.onto red.act positives low red.smul red.surj rfl h cycle test ind
  have rank := rank_of_card one ((Nat.card_congr e.toEquiv).trans (bridge_card F charts.tail m))
  have z₂ : charts.tail.g ∘ₗ F.differential₁ = 0 := by
    rw [ContinuousTail.Extension.g,LinearMap.comp_assoc,F.square₁,LinearMap.comp_zero]
  obtain ⟨_,decomp⟩ := exists_lowDegrees F.square₀ z₂ h₀ one rank
  have surj := ContinuousTail.surjective_of_compactH3 G
    (ContinuousTail.compactH3_vanish G D.fixed D.topDual)
  obtain ⟨he,hh⟩ := charts.tail.exact_of_pt charts.residualTail red.onto D.ker red.act
    (fun v => (charts v).red) (fun v => (charts v).onto) nil charts.degree2 D.cd surj
  have radical := diagram_radical F G red.onto D.kernel positives red.act red.pair
    (fun _ hr => hr) (reducedTrace_spec A red.surj D.tr) good D.kill₀ D.sim₀ vanish
    tateDual lag D.compact
  exact (F.admissible f χ (fun v => (charts v).good)).minimal_skew D.kill D.sim
    charts.tail.criterion nil charts.tail.z₃ charts.tail.zz decomp he hh D.fix_quot D.half_spec radical

set_option maxHeartbeats 1500000 in
/-- The one integral matrix and contraction for a prescribed global
residual basis. The basis comparison refers to the actual inclusion
of the paired minimal model, after the degree-two coordinate change. -/
theorem presentation (b : Basis ι k (GlobalSelmer G)) :
    letI := RingHom.ker_isMaximal_of_surjective red.ρ red.surj
    ∃ h : (ι → E) →ₗ[E] F.X, ∃ M : Matrix ι ι E, ∃ T : Tail.Model
      F.differential₀ F.differential₁ charts.tail.g charts.tail.d
      (charts.tail.g ∘ₗ sectionMap (RingHom.ker red.ρ) charts.tail.g) (action M),
      Presentation.IsPresentation (RingHom.ker red.ρ) D.half h D.cups T ∧
      ∀ i, ∃ z : selmerCycles G, z.val = p ∘ (T.low.i₁ (Pi.single i 1)).val.1 ∧
        classOfGlobal G z = b i := by
  letI := RingHom.ker_isMaximal_of_surjective red.ρ red.surj
  obtain ⟨h,closed,reprs⟩ := D.lift_basis b
  obtain ⟨M,T,model⟩ := D.presentation_of_columns h closed ⟨b,reprs⟩
  refine ⟨h,M,T,model,fun i => ?_⟩
  obtain ⟨z,hz,hb⟩ := reprs i
  refine ⟨z,hz.trans ?_,hb⟩
  have e := (one_zero_iff F D.nil.choose_spec (fun v => (charts v).terms) D.ker _).mpr
    (model.lifts (Pi.single i 1))
  rw [Submodule.coe_sub,map_sub,sub_eq_zero] at e
  exact congrArg Prod.fst e

end Data
end Selmer.MixedModel

#print axioms Selmer.MixedModel.Data.presentation_of_columns
#print axioms Selmer.MixedModel.Data.presentation
