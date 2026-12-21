import Bridge.PrimeFixedJet
import Selmer.SwitchSlope
import Selmer.FixedDiagram

/-!
# Reading a fixed diagram in mixed characteristic

Read the coefficients first through the residual field. Every constant
generator of a positive term becomes a constant section of its actual
reduction. This proves the two submodule containments for arbitrary
switch directions, allowing all older cross terms.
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

abbrev beta : A →+* R := (algebraMap k R).comp ρ
abbrev lift : A →+* R[ε] := (algebraMap R R[ε]).comp (beta (R := R) ρ)
abbrev scalarMap : GroupRing A (Switches ι p) →+* R[ε] :=
  readAt (lift ρ) t sq hp
abbrev vec : (I → GroupRing A (Switches ι p)) →+ Jet.V R (I → R) :=
  readVector (lift ρ) t sq hp (flow R I)

abbrev red : (I → GroupRing A (Switches ι p)) →+ (I → k) :=
  (mapVector (residue (Switches ι p) ρ)).toAddMonoidHom

abbrev inc (k R : Type*) [Field k] [CommRing R] [Algebra k R] :
    (I → k) →+ (I → R) :=
  (mapVector (algebraMap k R)).toAddMonoidHom

abbrev sectionJet (k R : Type*) [Field k] [CommRing R] [Algebra k R] :
    (I → k) →+ Jet.V R (I → R) :=
  (Jet.incl R).comp (inc k R)

theorem smul (b : GroupRing A (Switches ι p)) (x : I → GroupRing A (Switches ι p)) :
    vec ρ t sq hp (b • x) = scalarMap ρ t sq hp b • vec ρ t sq hp x := by
  change flow R I (vectorOver (lift ρ) («prefix» t sq hp) (b • x)) =
    _ • flow R I (vectorOver (lift ρ) («prefix» t sq hp) x)
  rw [vectorOver_smul,map_smul]
  rfl

theorem generators (x : I → A) :
    vec ρ t sq hp (embed (Switches ι p) x) =
      sectionJet k R (red ρ (embed (Switches ι p) x)) := by
  have h : vectorOver (lift ρ) («prefix» t sq hp) (embed (Switches ι p) x) =
      (algebraMap R R[ε]) ∘ (inc k R (red ρ (embed (Switches ι p) x))) := by
    funext j
    change evalOver (lift ρ) («prefix» t sq hp) (scalar _ (x j)) =
      algebraMap R R[ε] (algebraMap k R (ρ (eval (1 : Switches ι p →* A)
        (scalar _ (x j)))))
    rw [evalOver_scalar,eval_scalar]
    rfl
  exact (congrArg (flow R I) h).trans (flow_constant _)

theorem residue_compat (σ : R →ₐ[k] k) (x : I → GroupRing A (Switches ι p)) :
    (fun i => σ (Jet.fst (vec ρ t sq hp x) i)) = red ρ x := by
  have h := readAt_residue (lift ρ) t sq hp (ProjectiveTables.JetRing.residue σ.toRingHom)
    ρ (fun a => σ.commutes (ρ a))
  exact funext fun j => DFunLike.congr_fun h (x j)

variable [Fintype I] [DecidableEq I] [StarRing R]
  (a : Γ →* Matrix I I A) (ν : Γ →* Switches ι p)
  {Λ d : Type*} [Group Λ] {f : Translation.Form R (I → R)} (c : Cochain f Λ d)
  (dir : Direction Λ R) (π : Γ →* Λ)

theorem action (h : ι) (eps : t h = ε) (other : ∀ i, i ≠ h → (t i).snd = 0)
    (η : Γ → Fin p) (inverse : ∀ g, (ν g).toAdd h = -η g)
    (slope : ∀ g, dir.ψ (π g) = ((η g).val : R))
    (base : ∀ g x, c.L (π g) x = («prefix» t sq hp (ν g)).fst • ((a g).map (beta ρ) *ᵥ x))
    (g : Γ) (x : I → GroupRing A (Switches ι p)) :
    vec ρ t sq hp (universal a ν g x) = Jet.L c dir (π g) (vec ρ t sq hp x) := by
  change flow R I (vectorOver (lift ρ) («prefix» t sq hp) (universal a ν g x)) =
    Jet.L c dir (π g) (flow R I (vectorOver (lift ρ) («prefix» t sq hp) x))
  rw [actionOver]
  exact signed_action a ν (beta ρ) t sq hp c dir π h eps other η inverse slope base _ _

end ECPoints.Global.Prime.Excision.Read

#print axioms ECPoints.Global.Prime.Excision.Read.generators
#print axioms ECPoints.Global.Prime.Excision.Read.residue_compat
#print axioms ECPoints.Global.Prime.Excision.Read.action
