import Bridge.PrimeFixedRead
import Selmer.WeilLocalPlaces

/-!
# Images of old positive terms under the signed reading

No lifts of individual cocycles are chosen. The chart reduction sends
each universal constant generator into the old residual submodule.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000

namespace ECPoints.Global.Prime.Excision.Read
open Selmer Boundary ContinuousFibre Primitive ResidualRows
open Module Function Frobenius SwitchRing Normalize Matrix DualNumber TrivSqZeroExt
open scoped Selmer.Pairing Classical
variable {k A R I ι Γ : Type*} [Field k] [CommRing A] [CommRing R] [Algebra k R] [Group Γ]
  {p : ℕ} [NeZero p] [Fintype ι] [DecidableEq ι]
  (ρ : A →+* k) (t : ι → R[ε]) (sq : ∀ i, t i ^ 2 = 0) (hp : (p : R[ε]) = 0)

variable [Fintype I] [DecidableEq I] {S : Type*} {P : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, P.D v → Filter (P.D v)}
  {a : Γ →* Matrix I I A} {ν : Γ →* Switches ι p} (Q : FixedDiagram P N O a ν)
  {μ : Γ →* Module.End k (I → k)} (G : Diagram P μ N O)
  [StarRing A] [StarRing k]
  {f : Translation.Form (GroupRing A (Switches ι p)) (I → GroupRing A (Switches ι p))}
  {f₀ : Translation.Form k (I → k)} {ω : Γ →* GroupRing A (Switches ι p)} {ξ : Γ →* k}
  {J : Ideal (GroupRing A (Switches ι p))}
  (charts : Chart.Family (red ρ) J f ω f₀ ξ Q.source G)

include charts in
theorem first (v : S) (x : P.D v → I → GroupRing A (Switches ι p))
    (hx : x ∈ (Q.source.pos v).u1) :
    (fun g => vec ρ t sq hp (x g)) ∈
      ConstantPositive.extend R[ε] ((sectionJet k R).compLeft (P.D v)) (G.pos v).u1 := by
  refine Constants.span_map (scalarMap ρ t sq hp) ((vec ρ t sq hp).compLeft (P.D v))
    (fun b z => funext fun g => smul ρ t sq hp b (z g)) ?_ x hx
  rintro _ ⟨z,rfl⟩
  let u := (embed (Switches ι p)).compLeft (P.D v) z.val
  have hu : u ∈ (Q.source.pos v).u1 := Submodule.subset_span ⟨z,rfl⟩
  have hu₀ := (charts v).low.one _ hu
  exact Submodule.subset_span ⟨⟨red ρ ∘ u,hu₀⟩,funext fun g =>
    (generators ρ t sq hp (z.val g)).symm⟩

include charts in
theorem second (v : S) (x : P.D v → P.D v → I → GroupRing A (Switches ι p))
    (hx : x ∈ (Q.source.pos v).u2) :
    (fun g h => vec ρ t sq hp (x g h)) ∈
      ConstantPositive.extend R[ε] (((sectionJet k R).compLeft (P.D v)).compLeft (P.D v))
        (G.pos v).u2 := by
  refine Constants.span_map (scalarMap ρ t sq hp)
    (((vec ρ t sq hp).compLeft (P.D v)).compLeft (P.D v))
    (fun b z => funext fun g => funext fun h => smul ρ t sq hp b (z g h)) ?_ x hx
  rintro _ ⟨z,rfl⟩
  let u := ((embed (Switches ι p)).compLeft (P.D v)).compLeft (P.D v) z.val
  have hu : u ∈ (Q.source.pos v).u2 := Submodule.subset_span ⟨z,rfl⟩
  have hu₀ := (charts v).positive.reduce _ hu
  exact Submodule.subset_span ⟨⟨_,hu₀⟩,funext fun g => funext fun h =>
    (generators ρ t sq hp (z.val g h)).symm⟩

omit [StarRing k] [StarRing A] in
theorem silent_source (v : S) (h : Q.base.pos v = Positive.silent _ _) :
    (Q.source.pos v).u1 = ⊥ ∧ (Q.source.pos v).u2 = ⊥ := by
  rw [WeilLocal.Place.source_silent Q v h]
  exact ⟨rfl,rfl⟩

end ECPoints.Global.Prime.Excision.Read

#print axioms ECPoints.Global.Prime.Excision.Read.first
#print axioms ECPoints.Global.Prime.Excision.Read.second
#print axioms ECPoints.Global.Prime.Excision.Read.silent_source
