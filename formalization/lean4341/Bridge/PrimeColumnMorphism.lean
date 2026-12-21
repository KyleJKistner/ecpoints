import Bridge.PrimeColumnBase
import Bridge.PrimeFixedImage

/-!
# First component of the signed reading

Specialization at all older parameters is obtained by projecting the
dual-number reading to its first component. The resulting map into
the old constant-positive diagram is an actual cochain map.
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


abbrev oldMap : GroupRing A (Switches ι p) →+* R :=
  (fstHom R R R).toRingHom.comp (scalarMap ρ t sq hp)

abbrev oldVector : (I → GroupRing A (Switches ι p)) →+ (I → R) :=
  (mapVector (oldMap ρ t sq hp)).toAddMonoidHom

theorem old_smul (b : GroupRing A (Switches ι p)) (x : I → GroupRing A (Switches ι p)) :
    oldVector ρ t sq hp (b • x) = oldMap ρ t sq hp b • oldVector ρ t sq hp x :=
  (mapVector (oldMap ρ t sq hp)).map_smulₛₗ _ _

theorem old_generators (x : I → A) :
    oldVector ρ t sq hp (embed (Switches ι p) x) =
      inc k R (red ρ (embed (Switches ι p) x)) :=
  congrArg Jet.fst (generators ρ t sq hp x)

theorem old_residue (σ : R →ₐ[k] k) (x : I → GroupRing A (Switches ι p)) :
    (fun i => σ (oldVector ρ t sq hp x i)) = red ρ x :=
  residue_compat ρ t sq hp σ x

theorem old_gen (g : Switches ι p) :
    oldMap ρ t sq hp (gen A g) = («prefix» t sq hp g).fst :=
  by rw [oldMap,scalarMap,readAt,RingHom.comp_apply,evalOver_gen]; rfl

theorem old_scalar (b : A) :
    oldMap ρ t sq hp (SwitchRing.scalar (Switches ι p) b) = algebraMap k R (ρ b) :=
  by rw [oldMap,scalarMap,readAt,RingHom.comp_apply,evalOver_scalar]; rfl

variable [Fintype I] [DecidableEq I]

theorem old_action (a : Γ →* Matrix I I A) (ν : Γ →* Switches ι p)
    (g : Γ) (x : I → GroupRing A (Switches ι p)) :
    oldVector ρ t sq hp (universal a ν g x) = («prefix» t sq hp (ν g)).fst •
      (((a g).map ρ).map (algebraMap k R) *ᵥ oldVector ρ t sq hp x) := by
  change oldVector ρ t sq hp (gen A (ν g) • (((a g).map (SwitchRing.scalar (Switches ι p))) *ᵥ x)) = _
  rw [old_smul,old_gen]
  have h : ((a g).map (SwitchRing.scalar (Switches ι p))).map (oldMap ρ t sq hp) =
      ((a g).map ρ).map (algebraMap k R) := Matrix.ext fun _ _ => old_scalar ρ t sq hp _
  have e := RingHom.map_mulVec (oldMap ρ t sq hp) ((a g).map (SwitchRing.scalar (Switches ι p))) x
  rw [h] at e
  exact congrArg (fun y : I → R => («prefix» t sq hp (ν g)).fst • y) (funext e)

variable {S : Type*} {P : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, P.D v → Filter (P.D v)}
  {a : Γ →* Matrix I I A} {ν : Γ →* Switches ι p} (Q : FixedDiagram P N O a ν)
  {μ : Γ →* Module.End k (I → k)} (G : Diagram P μ N O)
  [StarRing A] [StarRing k]
  {f : Translation.Form (GroupRing A (Switches ι p)) (I → GroupRing A (Switches ι p))}
  {f₀ : Translation.Form k (I → k)} {ω : Γ →* GroupRing A (Switches ι p)} {ξ : Γ →* k}
  {J : Ideal (GroupRing A (Switches ι p))}
  (charts : Chart.Family (red ρ) J f ω f₀ ξ Q.source G)

include charts in
theorem old_first (v : S) (x : P.D v → I → GroupRing A (Switches ι p))
    (hx : x ∈ (Q.source.pos v).u1) :
    (fun g => oldVector ρ t sq hp (x g)) ∈
      ConstantPositive.extend R ((inc k R).compLeft (P.D v)) (G.pos v).u1 := by
  refine Constants.span_map (oldMap ρ t sq hp) ((oldVector ρ t sq hp).compLeft (P.D v))
    (fun b z => funext fun g => old_smul ρ t sq hp b (z g)) ?_ x hx
  rintro _ ⟨z,rfl⟩
  let u := (embed (Switches ι p)).compLeft (P.D v) z.val
  have hu : u ∈ (Q.source.pos v).u1 := Submodule.subset_span ⟨z,rfl⟩
  have hu₀ := (charts v).low.one _ hu
  exact Submodule.subset_span ⟨⟨red ρ ∘ u,hu₀⟩,funext fun g =>
    (old_generators ρ t sq hp (z.val g)).symm⟩

include charts in
theorem old_second (v : S) (x : P.D v → P.D v → I → GroupRing A (Switches ι p))
    (hx : x ∈ (Q.source.pos v).u2) :
    (fun g h => oldVector ρ t sq hp (x g h)) ∈
      ConstantPositive.extend R (((inc k R).compLeft (P.D v)).compLeft (P.D v))
        (G.pos v).u2 := by
  refine Constants.span_map (oldMap ρ t sq hp)
    (((oldVector ρ t sq hp).compLeft (P.D v)).compLeft (P.D v))
    (fun b z => funext fun g => funext fun h => old_smul ρ t sq hp b (z g h)) ?_ x hx
  rintro _ ⟨z,rfl⟩
  let u := ((embed (Switches ι p)).compLeft (P.D v)).compLeft (P.D v) z.val
  have hu : u ∈ (Q.source.pos v).u2 := Submodule.subset_span ⟨z,rfl⟩
  have hu₀ := (charts v).positive.reduce _ hu
  exact Submodule.subset_span ⟨⟨_,hu₀⟩,funext fun g => funext fun h =>
    (old_generators ρ t sq hp (z.val g h)).symm⟩


variable {β : Γ →* Module.End R (I → R)} (lc : LC₁ N β)
  (fixed : Constants.Fixed G (inc k R) β)

include charts in
theorem old_morphism
    (action : ∀ g x, β g x = («prefix» t sq hp (ν g)).fst •
      (((a g).map ρ).map (algebraMap k R) *ᵥ x)) :
    FibreMorphism.Data Q.source (Constants.diagram G (inc k R) lc fixed)
      (oldMap ρ t sq hp) (oldVector ρ t sq hp) where
  smul := old_smul ρ t sq hp
  act g x := (old_action ρ t sq hp a ν g x).trans (action g _).symm
  reduce₁ := old_first ρ t sq hp Q G charts
  reduce₂ := old_second ρ t sq hp Q G charts

end ECPoints.Global.Prime.Excision.Read
#print axioms ECPoints.Global.Prime.Excision.Read.old_morphism
#print axioms ECPoints.Global.Prime.Excision.Read.old_residue
